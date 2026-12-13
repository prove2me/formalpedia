-- Prove2me | solution 1 for ChachaPolyCt.kernelOpenOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T19:49:48.442953+00:00
-- url     : https://prove2.me/submissions/1ba2572c-9f36-4e6a-ba1a-a4fe39989b02

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Mathlib.Tactic.IntervalCases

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

theorem inRange_add (x : BitVec 64) (n i : Nat) (h : x.toNat + n < 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of x i (by omega)]
  omega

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

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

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

end Q772

namespace Q772

end Q772
end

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

section
/-!
# q794 open kernel: register-only instruction shapes

Adapted from `Q794S.Ops`: `Pure D VD s t` also records the vector registers kept (all but `VD`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- `t` is `s` after register-only work writing at most the GPRs `D` and the vector registers `VD`. -/
structure Pure (D VD : List (BitVec 5)) (s t : State) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  status : t.status = s.status
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails
  os : t.os = s.os
  regs : ∀ j, j ∉ D → t.regs.read j = s.regs.read j
  vregs : ∀ j, j ∉ VD → t.vregs.read j = s.vregs.read j

theorem Pure.refl (D VD : List (BitVec 5)) (s : State) : Pure D VD s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Pure.trans {D D' VD VD' : List (BitVec 5)} {s t u : State} (h : Pure D VD s t)
    (g : Pure D' VD' t u) : Pure (D ++ D') (VD ++ VD') s u :=
  ⟨g.mem.trans h.mem, g.sp.trans h.sp, g.status.trans h.status, g.dit.trans h.dit, g.tp.trans h.tp,
    g.fpsr.trans h.fpsr, g.excl.trans h.excl, g.os.trans h.os,
    fun j hj => (g.regs j (fun h' => hj (List.mem_append_right _ h'))).trans
      (h.regs j (fun h' => hj (List.mem_append_left _ h'))),
    fun j hj => (g.vregs j (fun h' => hj (List.mem_append_right _ h'))).trans
      (h.vregs j (fun h' => hj (List.mem_append_left _ h')))⟩

theorem Pure.mono {D D' VD VD' : List (BitVec 5)} {s t : State} (h : Pure D VD s t)
    (hs : ∀ j ∈ D, j ∈ D') (hv : ∀ j ∈ VD, j ∈ VD') : Pure D' VD' s t :=
  { h with regs := fun j hj => h.regs j (fun h' => hj (hs j h')),
           vregs := fun j hj => h.vregs j (fun h' => hj (hv j h')) }

theorem vrd_wr (s : State) (d j : BitVec 5) (x : BitVec 128) (h : j ∉ [d]) :
    (s.writeVReg128 d x).vregs.read j = s.vregs.read j := by
  have hj : j ≠ d := by simpa using h
  simp [CpuState.writeVReg128, VRegFile.read, VRegFile.write, hj]

theorem pure_v (s : State) (d : BitVec 5) (x : BitVec 128) (D : List (BitVec 5)) :
    Pure D [d] s ((s.writeVReg128 d x).advancePC) ∧ ((s.writeVReg128 d x).advancePC).pc = s.pc + 4#64 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun j h => vrd_wr s d j x h⟩, rfl⟩

theorem pure_nop (s : State) (D VD : List (BitVec 5)) :
    Pure D VD s s.advancePC ∧ s.advancePC.pc = s.pc + 4#64 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

theorem rd_wr (s : State) (w : Width) (d j : BitVec 5) (x : BitVec 64) (h : j ∉ [d]) :
    (s.writeReg w (.gpr d) x).regs.read j = s.regs.read j := by
  have hj : j ≠ d := by simpa using h
  simp only [CpuState.writeReg, CpuState.writeReg64]
  split <;> simp [RegFile.read, RegFile.write, hj]

def wrF (s : State) (w : Width) (rd : Reg) (x : BitVec 64) (o : Option PState) : State :=
  match o with
  | some ps => (s.writeReg w rd x).setPState ps
  | none => s.writeReg w rd x

theorem pure_g (s : State) (w : Width) (d : BitVec 5) (x : BitVec 64) (o : Option PState)
    (VD : List (BitVec 5)) :
    Pure [d] VD s (wrF s w (.gpr d) x o).advancePC ∧ (wrF s w (.gpr d) x o).advancePC.pc = s.pc + 4#64 := by
  cases o <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rd_wr s w d j x h,
    fun _ _ => rfl⟩, rfl⟩

theorem pure_z (s : State) (w : Width) (x : BitVec 64) (o : Option PState) (VD : List (BitVec 5)) :
    Pure [] VD s (wrF s w .xzr x o).advancePC ∧ (wrF s w .xzr x o).advancePC.pc = s.pc + 4#64 := by
  cases o <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rfl, fun _ _ => rfl⟩, rfl⟩

theorem pure_zr (s : State) (w : Width) (d : BitVec 5) (x : BitVec 64) (VD : List (BitVec 5)) :
    Pure [d] VD s (s.writeReg w (Reg.fromZRBits d) x).advancePC ∧
      (s.writeReg w (Reg.fromZRBits d) x).advancePC.pc = s.pc + 4#64 := by
  unfold Reg.fromZRBits
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j h => rfl, fun _ _ => rfl⟩, rfl⟩
  · exact pure_g s w d x none VD

/-- The register-only instruction shapes of the open kernel. -/
inductive Op where
  | vadd (d n m : BitVec 5)
  | vsub (d n m : BitVec 5)
  | veor (d n m : BitVec 5)
  | vand (d n m : BitVec 5)
  | vorr (d n m : BitVec 5)
  | ushr20 (d n : BitVec 5)
  | sli12 (d n : BitVec 5)
  | ushr25 (d n : BitVec 5)
  | sli7 (d n : BitVec 5)
  | rev32 (d n : BitVec 5)
  | vnot (d n : BitVec 5)
  | tbl (d n m : BitVec 5)
  | zip1s (d n m : BitVec 5)
  | zip2s (d n m : BitVec 5)
  | zip1d (d n m : BitVec 5)
  | zip2d (d n m : BitVec 5)
  | ext (d n m : BitVec 5) (imm : BitVec 4)
  | dup (d n : BitVec 5)
  | ins (d n : BitVec 5) (imm5 : BitVec 5)
  | insE (d n : BitVec 5) (imm5 : BitVec 5) (imm4 : BitVec 4)
  | nop
  | umov0 (d n : BitVec 5)
  | umov1 (d n : BitVec 5)
  | umovb (d n : BitVec 5)
  | adds (d n m : BitVec 5)
  | add (d n m : BitVec 5)
  | sub (d n m : BitVec 5)
  | subs (d n m : BitVec 5)
  | mul (d n m : BitVec 5)
  | umulh (d n m : BitVec 5)
  | adc (d n m : BitVec 5)
  | adcz (d n : BitVec 5)
  | adcs (d n m : BitVec 5)
  | sbcs (d n m : BitVec 5)
  | andi (d n : BitVec 5) (mask : BitVec 64)
  | orrz (d : BitVec 5) (mask : BitVec 64)
  | extr (d n m : BitVec 5) (lsb : Nat)
  | ubfm (d n : BitVec 5) (immr imms : Nat)
  | movz (d : BitVec 5) (imm : BitVec 16)
  | mov (d m : BitVec 5)
  | csel (d n m : BitVec 5) (c : CondCode)
  | neg (d m : BitVec 5)
  | subi (d n : BitVec 5) (imm : BitVec 12)
  | subsi (d n : BitVec 5) (imm : BitVec 12)
  | addsi (d n : BitVec 5) (imm : BitVec 12)
  | cmpi (n : BitVec 5) (imm : BitVec 12)
  | cmp (n m : BitVec 5)

def Op.instr : Op → Instr
  | .vadd d n m => .simdThreeSame true false 2#2 m 0x10#5 n d
  | .vsub d n m => .simdThreeSame true true 2#2 m 0x10#5 n d
  | .veor d n m => .simdThreeSame true true 0#2 m 3#5 n d
  | .vand d n m => .simdThreeSame true false 0#2 m 3#5 n d
  | .vorr d n m => .simdThreeSame true false 2#2 m 3#5 n d
  | .ushr20 d n => .simdImmShift true true 5#4 4#3 0#5 n d
  | .sli12 d n => .simdImmShift true true 5#4 4#3 0xa#5 n d
  | .ushr25 d n => .simdImmShift true true 4#4 7#3 0#5 n d
  | .sli7 d n => .simdImmShift true true 4#4 7#3 0xa#5 n d
  | .rev32 d n => .simdTwoRegMisc true true 1#2 0#5 n d
  | .vnot d n => .simdTwoRegMisc true true 0#2 5#5 n d
  | .tbl d n m => .simdTbl true m 0#2 false n d
  | .zip1s d n m => .simdPermute true 2#2 m 3#3 n d
  | .zip2s d n m => .simdPermute true 2#2 m 7#3 n d
  | .zip1d d n m => .simdPermute true 3#2 m 3#3 n d
  | .zip2d d n m => .simdPermute true 3#2 m 7#3 n d
  | .ext d n m imm => .simdExt true m imm n d
  | .dup d n => .simdInsDup true false 4#5 1#4 n d
  | .ins d n imm5 => .simdInsDup true false imm5 3#4 n d
  | .insE d n imm5 imm4 => .simdInsDup true true imm5 imm4 n d
  | .nop => .nop
  | .umov0 d n => .simdInsDup true false 8#5 7#4 n d
  | .umov1 d n => .simdInsDup true false 0x18#5 7#4 n d
  | .umovb d n => .simdInsDup false false 1#5 7#4 n d
  | .adds d n m => .addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .add d n m => .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .sub d n m => .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .subs d n m => .addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr m) .LSL 0
  | .mul d n m => .dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr m) .xzr
  | .umulh d n m => .dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr
  | .adc d n m => .addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr m)
  | .adcz d n => .addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr
  | .adcs d n m => .addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr m)
  | .sbcs d n m => .addSubCarry .W64 .SUBS (.gpr d) (.gpr n) (.gpr m)
  | .andi d n mask => .logicalImm .W64 .AND (.gpr d) (.gpr n) mask
  | .orrz d mask => .logicalImm .W64 .ORR (.gpr d) .xzr mask
  | .extr d n m lsb => .extr .W64 (.gpr d) (.gpr n) (.gpr m) lsb
  | .ubfm d n immr imms => .bitfield .W64 .UBFM (.gpr d) (.gpr n) immr imms
  | .movz d imm => .moveWide .W64 .MOVZ (.gpr d) imm 0
  | .mov d m => .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0
  | .csel d n m c => .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c
  | .neg d m => .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL 0
  | .subi d n imm => .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false
  | .subsi d n imm => .addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false
  | .addsi d n imm => .addSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false
  | .cmpi n imm => .addSubImm .W64 .SUBS .xzr (.gpr n) imm false
  | .cmp n m => .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0

/-- The GPRs a shape may write. -/
def Op.dst : Op → List (BitVec 5)
  | .umov0 d _ | .umov1 d _ | .umovb d _ | .adds d _ _ | .add d _ _ | .sub d _ _ | .subs d _ _
  | .mul d _ _
  | .umulh d _ _ | .adc d _ _ | .adcz d _ | .adcs d _ _ | .sbcs d _ _ | .andi d _ _ | .orrz d _
  | .extr d _ _ _ | .ubfm d _ _ _ | .movz d _ | .mov d _ | .csel d _ _ _ | .neg d _ | .subi d _ _
  | .subsi d _ _ | .addsi d _ _ => [d]
  | _ => []

/-- The vector registers a shape may write. -/
def Op.vdst : Op → List (BitVec 5)
  | .vadd d _ _ | .vsub d _ _ | .veor d _ _ | .vand d _ _ | .vorr d _ _ | .ushr20 d _ | .sli12 d _
  | .ushr25 d _ | .sli7 d _ | .rev32 d _ | .vnot d _ | .tbl d _ _ | .zip1s d _ _ | .zip2s d _ _
  | .zip1d d _ _ | .zip2d d _ _ | .ext d _ _ _ | .dup d _ | .ins d _ _ | .insE d _ _ _ => [d]
  | _ => []

def Op.ok : Op → Bool
  | .ins _ _ imm5 => imm5.extractLsb' 0 4 != 0#4
  | .insE _ _ imm5 _ => imm5.extractLsb' 0 4 != 0#4
  | _ => true

theorem op_exec (op : Op) (hok : op.ok = true) (s : State) :
    Pure op.dst op.vdst s (execInstPure op.instr s) ∧ (execInstPure op.instr s).pc = s.pc + 4#64 := by
  cases op
  case ins d n imm5 =>
    have h : (imm5.extractLsb' 0 4 == 0#4) = false := by simpa [Op.ok] using hok
    simp (config := { decide := true }) only [Op.instr, Op.dst, Op.vdst, execInstPure, h, if_true,
      if_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or, Bool.false_eq_true]
    exact pure_v _ _ _ _
  case insE d n imm5 imm4 =>
    have h : (imm5.extractLsb' 0 4 == 0#4) = false := by simpa [Op.ok] using hok
    simp (config := { decide := true }) only [Op.instr, Op.dst, Op.vdst, execInstPure, h, if_true,
      if_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or, Bool.false_eq_true]
    exact pure_v _ _ _ _
  all_goals
    simp (config := { decide := true }) only [Op.instr, Op.dst, Op.vdst, execInstPure, execAddSubShift,
      execAddSubCarry, execDataProc3, execLogicalImm, execLogicalShift, execBitfield, execMoveWide,
      execCondSelect, execAddSubImm, if_true, if_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or,
      Bool.false_eq_true]
  all_goals first
    | exact pure_v _ _ _ _
    | exact pure_nop _ _ _
    | exact pure_zr _ _ _ _ _
    | exact pure_g _ _ _ _ none _
    | (generalize evalAddSub _ _ _ _ _ = p; obtain ⟨r, o⟩ := p; first
        | exact pure_g s .W64 _ r o _ | exact pure_z s .W64 r o _)
    | (generalize evalLogical _ _ _ _ _ = p; obtain ⟨r, o⟩ := p; first
        | exact pure_g s .W64 _ r o _ | exact pure_z s .W64 r o _)

theorem op_eff (op : Op) : isDitCovered op.instr = true ∧
    (∀ s s' : State, instEffectsBase s s' op.instr = []) ∧ op.instr ≠ .system false 0#16 := by
  cases op <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

end Q794O
end

section
/-!
# q794 open kernel: running blocks of register-only instructions in lockstep
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The address of file offset `o` of the code segment. -/
abbrev pcOf (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

/-- Both runs return to the kernel's only call site. -/
def RA (s₀ : Bool → State) : Prop := ∀ b, (s₀ b).regs.read 30 = 0x10043f8#64

/-- The helper, the seal kernel and the open kernel: offsets `[0x5900, 0x7fe0)`. -/
def InK (o : Nat) : Prop := 0x5900 ≤ o ∧ o + 4 ≤ 0x7fe0 ∧ o % 4 = 0

theorem inK_ho {o : Nat} (h : InK o) : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) :=
  ⟨by have := h.2.1; omega, Or.inr (by have := h.1; omega)⟩

theorem inK_ra {o : Nat} (hR : RA s₀) (h : InK o) : ∀ b, pcOf o ≠ (s₀ b).regs.read 30 := by
  intro b e
  rw [hR b] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat] at this
  have h1 := h.1; have h2 := h.2.1
  simp at this
  omega

theorem pcOf_add (o n : Nat) : pcOf o + BitVec.ofNat 64 n = pcOf (o + n) := by
  rw [pcOf, pcOf, ← BitVec.ofNat_add, Nat.add_assoc]

theorem pcOf_add4 (o : Nat) : pcOf o + 4#64 = pcOf (o + 4) := pcOf_add o 4

theorem good_pure {S T : Bool → State} {D VD : Bool → List (BitVec 5)} (hg : Good S)
    (h : ∀ b, Pure (D b) (VD b) (S b) (T b)) : Good T := fun b =>
  ⟨(h b).mem ▸ (hg b).1, (h b).status.trans (hg b).2.1, (h b).dit.trans (hg b).2.2⟩

/-- One instruction, the next states given. -/
theorem kx (hR : RA s₀) (o : Nat) (hk : InK o) (i : Instr) (eff : List Effect) {S : Bool → State}
    (T : Bool → State) (hdec : decode (word o) = some i) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hx : ∀ b, execInstPure i (S b) = T b) (he : ∀ b, instEffects (S b) (T b) i = eff)
    (hc : Clean eff)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach k s₀ T Q) : Reach k s₀ S Q :=
  step (pcOf o) o i eff (fun b _ => T b) hdec rfl (inK_ho hk) hk.2.2 hi hg hpc (inK_ra hR hk) hx he
    hc h hsp

/-- One register-only instruction without effects, the next states given. -/
theorem kxp (hR : RA s₀) (o : Nat) (hk : InK o) (i : Instr) {S : Bool → State}
    (T : Bool → State) (hdec : decode (word o) = some i)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach k s₀ T Q)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) : Reach k s₀ S Q := by
  refine kx hR o hk i [] T hdec hi hg hpc hx (fun b => ?_) clean_nil hsp h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-- A block of register-only instructions: the continuation is asked for every outcome. -/
theorem kblk (hR : RA s₀) (l : List Op) (hok : l.all Op.ok = true) (o : Nat)
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x7fe0) (h4 : o % 4 = 0)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T : Bool → State, (∀ b, Pure (l.flatMap Op.dst) (l.flatMap Op.vdst) (S b) (T b)) →
      (∀ b, (T b).pc = pcOf (o + 4 * l.length)) →
      (∀ b, T b = l.foldl (fun s op => execInstPure op.instr s) (S b)) → Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  induction l generalizing o S with
  | nil => exact h S (fun b => Pure.refl _ _ _) (fun b => by simpa using hpc b) (fun b => rfl)
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_eff op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hr' : 0x5900 ≤ o ∧ o + 4 * (l.length + 1) ≤ 0x7fe0 := by
      simpa only [List.length_cons] using hr
    have hk : InK o := ⟨hr.1, by omega, h4⟩
    have ex := fun b => op_exec op hok.1 (S b)
    refine kxp hR o hk op.instr (fun b => execInstPure op.instr (S b)) (by simpa using d0) hg hpc
      (fun b => rfl) (fun b hb => by rw [(ex b).1.sp]; exact hb) ?_ c.2.2 c.1 c.2.1
    refine ih hok.2 (o + 4) (fun n hn => ?_) (by omega) (by omega)
      (good_pure hg (fun b => (ex b).1)) (fun b => by rw [(ex b).2, hpc b, pcOf_add4]) ?_
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · intro T hT hTpc hTe
      refine h T (fun b => ?_) ?_ (fun b => hTe b)
      rotate_left
      · intro b
        rw [hTpc b, List.length_cons, show o + 4 + 4 * l.length = o + 4 * (l.length + 1) by omega]
      have := ((ex b).1).trans (hT b)
      simpa [List.flatMap_cons] using this

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q794O
end

section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

end Q772

namespace Q772

end Q772
end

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

def mk (E : State) (V : Vw) (pc : BitVec 64) : State :=
  { E with regs := ⟨V.r⟩, sp := V.sp, pc := pc, pstate := V.ps, mem := V.m, vregs := ⟨V.v⟩ }

def setR (V : Vw) (d : BitVec 5) (x : BitVec 64) : Vw :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.v⟩
def setM (V : Vw) (m : Memory) : Vw := ⟨V.r, V.sp, V.ps, m, V.v⟩
def setVr (V : Vw) (d : BitVec 5) (x : BitVec 128) : Vw :=
  ⟨V.r, V.sp, V.ps, V.m, fun i => if i = d then x else V.v i⟩

def ofState (s : State) : Vw := ⟨s.regs.regs, s.sp, s.pstate, s.mem, s.vregs.regs⟩

def set (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = d then x else r i

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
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

section
/-!
# q772 Poly1305: straight-line runs of register instructions

`sem i V` is what the semantics itself does to the registers, `sp` and flags for a register
instruction `i`; `kblk` runs a whole list of them in one step.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
end

section
/-!
# q794: leaf contracts on the session-13 bundles

`plainCall_of_runs`: a leaf contract (`PlainCall`) from lockstep runs of the two entry states, with
the session-12 hypothesis shape (no `EnvOk` at entry) and postcondition (no `EnvKept`). `EnvKept`
follows from `PlainPre` at entry and `PlainPost` at the stop: the thread pointer and every permission
are kept, and the bytes a leaf call may write (its outputs and the stack below `sp`) are no
`FrozenStatic` byte (outputs by `PlainPre`, the stack because it is off the image).
-/

open Arm64 ChachaPolyCt

namespace Q794

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InThreadDesc, InErrno, InImage,
    InVmlock, vmlockAddr,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem got_img : ∀ a, InGot a → InImage a := fun a h => frozen_img a (Or.inl h)

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun a h => Or.inl h

/-- `EnvKept` of a leaf call. -/
theorem envKept_of_plain {sec : Secrets} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (hpre : PlainPre sec lo sh s₀) (hpost : PlainPost lo sh s₀ s) : EnvKept s₀ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfz, hst⟩ := hpre
  obtain ⟨-, hfr, hpk, -, htp, -⟩ := hpost
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => (hfr a ?_).2.2⟩
  rintro (⟨y, hy, hx⟩ | hx)
  · exact hfz y hy a hx ha
  · exact (hst.2.2 a hx).2 (frozen_img a ha)

/-- A leaf contract from lockstep runs, in the session-12 shape. -/
theorem plainCall_of_runs (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ →
      ImageLoaded s₂ → ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₁ ∧ pre p s₁)) →
      (s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₂ ∧ pre p s₂)) →
      LowEq p.sec s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Q772.Runs k s₁ s₁ s₁' tr₁ ∧ Q772.Runs k s₂ s₂ s₂' tr₂ ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ _w : Unit, LowEq (secOut p s₁) s₁' s₂' ∧
          (s₁'.dit = s₁.dit ∧ (PlainPost p.stackLo (sh p) s₁ s₁' ∧ post p s₁ s₁')) ∧
          (s₂'.dit = s₂.dit ∧ (PlainPost p.stackLo (sh p) s₂ s₂' ∧ post p s₂ s₂'))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by
  unfold PlainCall CtCall
  refine Q772.ctCall_of_runs k ?_
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨-, a7⟩ := h7
  obtain ⟨-, a8⟩ := h8
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl, ⟨d1, q1⟩, ⟨d2, q2⟩⟩ :=
    H p s₁ s₂ h1 h2 h3 h4 h5 h6 a7 a8 h9
  exact ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl,
    ⟨envKept_of_plain a7.2.2.2.1 q1.1, d1, q1⟩, ⟨envKept_of_plain a8.2.2.2.1 q2.1, d2, q2⟩⟩

end Q794
end

section
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

end Q772
end

section
open Arm64 ChachaPolyCt
namespace Q772

end Q772
end

section
open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

end Q772
end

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


end Q772
end

section
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

theorem rb_get (m : Memory) (a : BitVec 64) (n j : Nat) (h : j < n) :
    (readBytes m a n)[j]! = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold readBytes
  rw [getElem!_pos _ j (by simpa using h)]
  simp

theorem leWord_rb (m : Memory) (a : BitVec 64) (n i : Nat) (h : 4 * i + 3 < n) :
    leWord (readBytes m a n) i = m.read32 (a + BitVec.ofNat 64 (4 * i)) := by
  unfold leWord Mem.read32
  rw [rb_get _ _ _ _ h, rb_get _ _ _ _ (by omega), rb_get _ _ _ _ (by omega),
    rb_get _ _ _ _ (by omega)]
  have e : ∀ c : Nat, a + BitVec.ofNat 64 (4 * i + c) = a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c :=
    fun c => by rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e 3, e 2, e 1]
  simp only [BitVec.add_zero]
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 3#64) = b3
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 2#64) = b2
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 1#64) = b1
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i)) = b0
  show b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | omega
    | congr 1; omega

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

theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

theorem readable_congr {m m' : Memory} {a : BitVec 64}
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

def iter (n : Nat) (st : List (BitVec 32)) : List (BitVec 32) :=
  (List.range n).foldl (fun st _ => innerBlock st) st

theorem iter_succ (n : Nat) (st : List (BitVec 32)) : iter (n + 1) st = innerBlock (iter n st) := by
  simp [iter, List.range_succ]

end Q772
end

section
/-!
# q772 Poly1305: the closing step shared by the three contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

def Foot (sh : PlainShape) (stackLo sp : BitVec 64) (a : BitVec 64) : Prop :=
  PlainOut sh a ∨ stackBelow stackLo sp a

end Q772.Poly
end

section
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem rb_succ (m : Memory) (a : BitVec 64) (n : Nat) :
    readBytes m a (n + 1) = m.read8 a :: readBytes m (a + 1#64) n := by
  unfold readBytes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun j _ => ?_⟩
  show m.read8 (a + BitVec.ofNat 64 (j + 1)) = m.read8 (a + 1#64 + BitVec.ofNat 64 j)
  rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem le_rb4 (m : Memory) (a : BitVec 64) : leBytesToNum (readBytes m a 4) = (m.read32 a).toNat := by
  have e2 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (4 : Nat) = 0 + 1 + 1 + 1 + 1 from rfl, rb_succ, rb_succ, rb_succ, rb_succ, e2, e3]
  unfold Mem.read32
  simp only [BitVec.add_zero, toNat_append', leBytesToNum, readBytes, List.range_zero,
    List.map_nil, List.foldr_cons, List.foldr_nil]
  omega

theorem le_append (a b : List (BitVec 8)) :
    leBytesToNum (a ++ b) = leBytesToNum a + 256 ^ a.length * leBytesToNum b := by
  induction a with
  | nil => simp [leBytesToNum]
  | cons x a ih =>
    simp only [leBytesToNum, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_add, Nat.mul_comm (256 ^ a.length) 256, Nat.mul_assoc]
    omega

theorem rb_add (m : Memory) (a : BitVec 64) (n k : Nat) :
    readBytes m a (n + k) = readBytes m a n ++ readBytes m (a + BitVec.ofNat 64 n) k := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show m.read8 (a + BitVec.ofNat 64 (n + j)) = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

end Q772.Poly
end

section
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

section
variable (m : Memory) (B : BitVec 64) (j o : Nat)

end

/-! ## Word values -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

end

end Q772.Poly
end

section
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the five masked limbs of `init` are the clamped `r` (copied from q679) -/

namespace Q772.Poly

open Poly1305Boringssl

end Q772.Poly
end

section
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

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

end Q772.Poly
end

section
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

/-! ## Instructions -/

/-! ## Memory -/

/-! ## The loop -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setSp (V : Vw) (x : BitVec 64) : Vw := ⟨V.r, x, V.ps, V.m, V.v⟩

@[simp] theorem setSp_r (V : Vw) (x : BitVec 64) : (setSp V x).r = V.r := rfl
@[simp] theorem setSp_sp (V : Vw) (x : BitVec 64) : (setSp V x).sp = x := rfl
@[simp] theorem setSp_m (V : Vw) (x : BitVec 64) : (setSp V x).m = V.m := rfl
@[simp] theorem setSp_v (V : Vw) (x : BitVec 64) : (setSp V x).v = V.v := rfl

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

end Q772.Poly
end

section
/-!
# q772 Poly1305: more step lemmas (byte loads and stores, `ldr x`, pre/post-indexed pairs, `bl`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
end

section
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setPs (V : Vw) (x : PState) : Vw := ⟨V.r, V.sp, x, V.m, V.v⟩

@[simp] theorem setPs_r (V : Vw) (x : PState) : (setPs V x).r = V.r := rfl
@[simp] theorem setPs_sp (V : Vw) (x : PState) : (setPs V x).sp = V.sp := rfl
@[simp] theorem setPs_m (V : Vw) (x : PState) : (setPs V x).m = V.m := rfl
@[simp] theorem setPs_v (V : Vw) (x : PState) : (setPs V x).v = V.v := rfl
@[simp] theorem setPs_ps (V : Vw) (x : PState) : (setPs V x).ps = x := rfl

/-- The flags of `cmp a, b`. -/
def cmpf (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem cmpf_c (a b : BitVec 64) : (cmpf a b).c = decide (b.toNat ≤ a.toNat) := by
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = a.toNat + (2 ^ 64 - b.toNat) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    have := a.isLt
    have := b.isLt
    omega
  show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).zeroExtend 65 + a.zeroExtend 65))).msb = _
  rw [BitVec.msb_eq_decide, e]
  have := a.isLt
  have := b.isLt
  rw [decide_eq_decide]
  omega

theorem cmpf_z (a b : BitVec 64) : (cmpf a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub_res, beq_eq_decide, decide_eq_decide]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

/-! ## Copies into the buffer -/

section
variable {m0 m : Memory} {B src : BitVec 64} {u c i : Nat}

end

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
/-! # q794 open: condition flags of `cmp`/`subs` on small (nonnegative) operands -/

open Arm64 ChachaPolyCt Q772 Q772.Poly

namespace Q794O

theorem cmpf_nv (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (cmpf a b).v = false ∧ (cmpf a b).n = decide (a.toNat < b.toNat) := by
  have hs : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65)).toNat
      = (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by
    have mb : (~~~b).msb = true := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_not]; simp; omega
    have ma : a.msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp only [if_true, BitVec.toNat_add, BitVec.toNat_signExtend, mb, ma, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat, Bool.false_eq_true, if_false]
    omega
  have hr : ((AddWithCarry64 a (~~~b) true).1).toNat = (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 := by
    rw [sub_res, BitVec.toNat_sub]; omega
  have hr' : (AddWithCarry64 a (~~~b) true).1.msb = decide (a.toNat < b.toNat) := by
    rw [BitVec.msb_eq_decide, hr]
    by_cases h : a.toNat < b.toNat
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  refine ⟨?_, hr'⟩
  show ((((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65))).msb != (AddWithCarry64 a (~~~b) true).1.msb) = false
  rw [hr', BitVec.msb_eq_decide, hs]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true]
    have : 2 ^ (65 - 1) ≤ (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by omega
    simp only [this, decide_true]; rfl
  · simp only [h, decide_false]
    have : ¬ 2 ^ (65 - 1) ≤ (2 ^ 65 + a.toNat - b.toNat) % 2 ^ 65 := by omega
    simp only [this, decide_false]; rfl

theorem cond_ge (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .GE (cmpf a b) = decide (b.toNat ≤ a.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem cond_lt (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .LT (cmpf a b) = decide (a.toNat < b.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n]
  by_cases h : a.toNat < b.toNat <;> simp [h]

theorem cond_gt (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmpf a b) = decide (b.toNat < a.toNat) := by
  obtain ⟨v, n⟩ := cmpf_nv a b ha hb
  simp only [ConditionHolds, v, n, cmpf_z]
  by_cases h : a.toNat < b.toNat
  · have : a ≠ b := fun e => by subst e; omega
    simp [h, this]; omega
  · by_cases e : a = b
    · subst e; simp
    · have : a.toNat ≠ b.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      simp [h, e]; omega

theorem cond_le (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ConditionHolds .LE (cmpf a b) = decide (a.toNat ≤ b.toNat) := by
  have := cond_gt a b ha hb
  simp only [ConditionHolds] at this ⊢
  rw [this]
  by_cases h : b.toNat < a.toNat <;> simp [h] <;> omega

theorem cond_hi (a b : BitVec 64) :
    ConditionHolds .HI (cmpf a b) = decide (b.toNat < a.toNat) := by
  simp only [ConditionHolds, cmpf_c, cmpf_z]
  by_cases e : a = b
  · subst e; simp
  · have : a.toNat ≠ b.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
    by_cases h : b.toNat ≤ a.toNat <;> simp [h, e] <;> omega

theorem toNat_imm (k : Nat) (hk : k < 4096) : ((BitVec.ofNat 12 k).zeroExtend 64).toNat = k := by
  simp [BitVec.toNat_setWidth]; omega

theorem toNat_ofNat_lt (v : Nat) (hv : v < 2 ^ 63) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat]; omega

theorem lt_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .LT (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (v < k) := by
  rw [cond_lt _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem le_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .LE (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (v ≤ k) := by
  rw [cond_le _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem gt_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .GT (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k < v) := by
  rw [cond_gt _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem ge_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .GE (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k ≤ v) := by
  rw [cond_ge _ _ (by rw [toNat_ofNat_lt v hv]; exact hv) (by rw [toNat_imm k hk]; omega),
    toNat_ofNat_lt v hv, toNat_imm k hk]

theorem hi_imm (v k : Nat) (hv : v < 2 ^ 63) (hk : k < 4096) :
    ConditionHolds .HI (cmpf (BitVec.ofNat 64 v) ((BitVec.ofNat 12 k).zeroExtend 64)) = decide (k < v) := by
  rw [cond_hi, toNat_ofNat_lt v hv, toNat_imm k hk]

theorem ofNat_subk (j k : Nat) (hk : k < 4096) (h : k ≤ j) (hj : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_imm k hk]
  omega

theorem add_ofNat2 (a : BitVec 64) (x i : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (x + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem inbuf_add (x : BitVec 64) (len w i : Nat) (hb : x.toNat + len ≤ 2 ^ 64) (h : w + i < len) :
    InBuf (x, len) (x + BitVec.ofNat 64 w + BitVec.ofNat 64 i) := by
  rw [add_ofNat2]
  unfold InBuf InRange
  simp only
  rw [Q772.toNat_add_of x _ (by omega)]
  omega

end Q794O
end

section
/-!
# q794 open kernel: the invariant after the prologue

`Pub`: the public parameters (shared by both runs). `Env`: fixed facts about one run's entry state
`E` and its memory `M1` right after the prologue. `InvB`: what holds at every later step of that
run until the tag store: only the output buffer changed since `M1`, `sp` is the frame's, `x19`-`x28`
and the environment registers are the entry ones.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

structure Pub where
  out : BitVec 64
  inp : BitVec 64
  n : Nat
  ad : BitVec 64
  adLen : Nat
  data : BitVec 64
  sp0 : BitVec 64

/-- A byte of the output buffer. -/
def OutB (P : Pub) (a : BitVec 64) : Prop := InBuf (P.out, P.n) a

/-- A byte of the 80-byte frame. -/
def Frame (P : Pub) (a : BitVec 64) : Prop := InRange (P.sp0 - 80#64) 80 a

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

/-- Fixed facts of one run. `A` is the call's footprint (outputs and the stack below `sp0`). -/
structure Env (P : Pub) (A : BitVec 64 → Prop) (E : State) (M1 : Memory) : Prop where
  code : Code E.mem
  aRw : ∀ a, A a → IsRw E.mem a
  outA : ∀ a, OutB P a → A a
  dataA : ∀ a, InBuf (P.data, 48) a → A a
  frameA : ∀ a, Frame P a → A a
  w1 : Wrote (Frame P) E.mem M1
  rdInp : ∀ a, InBuf (P.inp, P.n) a → IsReadable E.mem a
  rdAd : ∀ a, InBuf (P.ad, P.adLen) a → IsReadable E.mem a
  rdRo : ∀ i, i < 64 → IsReadable E.mem (0x1000400#64 + BitVec.ofNat 64 i)
  bOut : P.out.toNat + P.n ≤ 2 ^ 64
  bInp : P.inp.toNat + P.n ≤ 2 ^ 64
  bAd : P.ad.toNat + P.adLen ≤ 2 ^ 64
  bData : P.data.toNat + 48 ≤ 2 ^ 64
  nLt : P.n < 2 ^ 38 - 64
  adLt : P.adLen < 2 ^ 63
  spLo : 1024 ≤ P.sp0.toNat
  spHi : P.sp0.toNat ≤ 2 ^ 48
  spAl : P.sp0.toNat % 16 = 0
  dataNotOut : ∀ a, InBuf (P.data, 48) a → ¬ OutB P a
  dataNotFrame : ∀ a, InBuf (P.data, 48) a → ¬ Frame P a
  outNotFrame : ∀ a, OutB P a → ¬ Frame P a
  inpNotFrame : ∀ a, InBuf (P.inp, P.n) a → ¬ Frame P a
  adNotFrame : ∀ a, InBuf (P.ad, P.adLen) a → ¬ Frame P a
  dataNotInp : ∀ a, InBuf (P.data, 48) a → ¬ InBuf (P.inp, P.n) a
  dataNotAd : ∀ a, InBuf (P.data, 48) a → ¬ InBuf (P.ad, P.adLen) a
  io : P.out = P.inp ∨ BufDisjoint (P.out, P.n) (P.inp, P.n)
  ctr0 : readLe E.mem (P.data + 32#64) 4 = 0
  status : E.status = .Running
  dit : E.dit = true
  spE : E.sp = P.sp0

/-- Every step after the prologue. -/
structure InvB (P : Pub) (E : State) (M1 : Memory) (s : State) : Prop where
  status : s.status = .Running
  dit : s.dit = true
  tp : s.tpidrEl0 = E.tpidrEl0
  fpsr : s.fpsr = E.fpsr
  excl : s.exclFails = E.exclFails
  os : s.os = E.os
  sp : s.sp = P.sp0 - 80#64
  w2 : Wrote (OutB P) M1 s.mem
  hi : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → s.regs.read i = E.regs.read i

/-- Both runs. -/
structure Ctx where
  P : Pub
  A : BitVec 64 → Prop
  E : Bool → State
  M1 : Bool → Memory
  env : ∀ b, Env P A (E b) (M1 b)
  ra : RA E

def I (C : Ctx) (S : Bool → State) : Prop := ∀ b, InvB C.P (C.E b) (C.M1 b) (S b)

/-- The registers a block may write without breaking `InvB`. -/
def Scratch (D : List (BitVec 5)) : Prop := ∀ j ∈ D, j.toNat < 19 ∨ j.toNat = 29 ∨ j.toNat = 30

instance (D : List (BitVec 5)) : Decidable (Scratch D) := by unfold Scratch; infer_instance

section
variable {P : Pub} {A : BitVec 64 → Prop} {E : State} {M1 : Memory} {s t : State}

theorem InvB.wrote (hE : Env P A E M1) (h : InvB P E M1 s) : Wrote A E.mem s.mem :=
  (hE.w1.mono hE.frameA).trans (h.w2.mono hE.outA)

theorem InvB.readable (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64}
    (ha : IsReadable E.mem a) : IsReadable s.mem a :=
  readable_congr ((h.wrote hE).perm a) ((h.wrote hE).vm a) ha

theorem InvB.rw (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64}
    (ha : IsRw E.mem a) : IsRw s.mem a := (h.wrote hE).isRw ha

theorem InvB.canRead (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64} {n : Nat}
    (ha : ∀ i, i < n → IsReadable E.mem (a + BitVec.ofNat 64 i)) : s.mem.canRead a n = true :=
  Poly.canRead_of n a fun i hi => h.readable hE (ha i hi)

theorem InvB.rwN (hE : Env P A E M1) (h : InvB P E M1 s) {a : BitVec 64} {n : Nat}
    (ha : ∀ i, i < n → A (a + BitVec.ofNat 64 i)) : RwN s.mem a n :=
  fun i hi => h.rw hE (hE.aRw _ (ha i hi))

theorem InvB.code (hE : Env P A E M1) (h : InvB P E M1 s) : Code s.mem := by
  intro i hi
  obtain ⟨hp, hr⟩ := hE.code i hi
  have w := h.wrote hE
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ (fun ha => ?_), hr]
  have := (hE.aRw _ ha).1
  rw [hp] at this
  cases this

theorem InvB.of_pure (h : InvB P E M1 s) {D VD : List (BitVec 5)} (hp : Pure D VD s t) (hD : Scratch D) :
    InvB P E M1 t := by
  refine ⟨hp.status.trans h.status, hp.dit.trans h.dit, hp.tp.trans h.tp, hp.fpsr.trans h.fpsr,
    hp.excl.trans h.excl, hp.os.trans h.os, hp.sp.trans h.sp, hp.mem ▸ h.w2, fun i h1 h2 h3 => ?_⟩
  rw [hp.regs i (fun hi => by have := hD i hi; omega)]
  exact h.hi i h1 h2 h3

end

theorem I.good {C : Ctx} {S : Bool → State} (h : I C S) : Good S := fun b =>
  ⟨(h b).code (C.env b), (h b).status, (h b).dit⟩

theorem I.of_pure {C : Ctx} {S T : Bool → State} (h : I C S) {D VD : List (BitVec 5)}
    (hp : ∀ b, Pure D VD (S b) (T b)) (hD : Scratch D) : I C T := fun b => (h b).of_pure (hp b) hD

theorem sp80 {P : Pub} (h : 1024 ≤ P.sp0.toNat) : (P.sp0 - 80#64).toNat = P.sp0.toNat - 80 := by
  rw [BitVec.toNat_sub]; simp; omega

theorem I.sp_le {C : Ctx} {S T : Bool → State} (hT : I C T) :
    ∀ b, (S b).sp.toNat ≤ (C.E b).sp.toNat → (T b).sp.toNat ≤ (C.E b).sp.toNat := by
  intro b _
  rw [(hT b).sp, (C.env b).spE, sp80 (C.env b).spLo]
  omega

end Q794O
end

section
/-!
# q794 open kernel: steps under the invariant (blocks, exact register values, branches)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-! ## Exact values of the public-register instructions -/

section
variable (s : State)

theorem rr (j : BitVec 5) (h : j ≠ 31#5) : s.readReg .W64 (.gpr j) = s.regs.read j := by
  simp [CpuState.readReg, CpuState.readReg64, h]

theorem wr_same (d : BitVec 5) (x : BitVec 64) (h : d ≠ 31#5) :
    (s.writeReg .W64 (.gpr d) x).regs.read d = x := by
  simp [CpuState.writeReg, CpuState.writeReg64, h, RegFile.read, RegFile.write]

theorem v_subi (d n : BitVec 5) (i : BitVec 12) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    (execInstPure (Op.subi d n i).instr s).regs.read d = s.regs.read n - i.zeroExtend 64 := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, Poly.subc64, ite_true, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_subsi (d n : BitVec 5) (i : BitVec 12) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    (execInstPure (Op.subsi d n i).instr s).regs.read d = s.regs.read n - i.zeroExtend 64 ∧
    (execInstPure (Op.subsi d n i).instr s).pstate = Poly.cmpf (s.regs.read n) (i.zeroExtend 64) := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, if_true, Poly.cmpf, ite_true, CpuState.advancePC, CpuState.setPState]
  exact ⟨by rw [wr_same _ d _ hd, Poly.subc64], trivial⟩

theorem v_cmpi (n : BitVec 5) (i : BitVec 12) (hn : n ≠ 31#5) :
    (execInstPure (Op.cmpi n i).instr s).pstate = Poly.cmpf (s.regs.read n) (i.zeroExtend 64) := by
  simp only [Op.instr, execInstPure, execAddSubImm, evalAddSub, rr s n hn, Bool.false_eq_true,
    if_false, if_true, Poly.cmpf]
  rfl

theorem v_movz (d : BitVec 5) (i : BitVec 16) (hd : d ≠ 31#5) :
    (execInstPure (Op.movz d i).instr s).regs.read d = i.zeroExtend 64 := by
  simp only [Op.instr, execInstPure, execMoveWide, CpuState.advancePC]
  rw [wr_same _ d _ hd]
  exact BitVec.shiftLeft_zero _

theorem v_mov (d m : BitVec 5) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.mov d m).instr s).regs.read d = s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  have z : s.readReg .W64 .xzr = 0#64 := rfl
  simp only [Op.instr, execInstPure, execLogicalShift, evalLogical, rr s m hm, e, z,
    BitVec.zero_or, CpuState.advancePC]
  exact wr_same _ d _ hd

theorem v_add (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.add d n m).instr s).regs.read d = s.regs.read n + s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, Poly.addc64, ite_false, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_sub (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.sub d n m).instr s).regs.read d = s.regs.read n - s.regs.read m := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, if_true, Poly.subc64, ite_true, CpuState.advancePC]
  rw [wr_same _ d _ hd]

theorem v_csel (d n m : BitVec 5) (c : CondCode) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.csel d n m c).instr s).regs.read d =
      if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m := by
  simp only [Op.instr, execInstPure, execCondSelect, rr s n hn, rr s m hm, CpuState.advancePC]
  split <;> exact wr_same _ d _ hd

end

/-! ## Steps under the invariant -/

instance (o : Nat) : Decidable (InK o) := by unfold InK; infer_instance

/-- Decode check of a block, by `decide +kernel`. -/
def DecOk (o : Nat) (l : List Op) : Prop :=
  (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)

instance (o : Nat) (l : List Op) : Decidable (DecOk o l) := by unfold DecOk; infer_instance

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

theorem cblk (l : List Op) (o : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure (l.flatMap Op.dst) (l.flatMap Op.vdst) (S b) (T b)) →
      (∀ b, (T b).pc = pcOf (o + 4 * l.length)) →
      (∀ b, T b = l.foldl (fun s op => execInstPure op.instr s) (S b)) → Reach k C.E T Q)
    (hok : l.all Op.ok = true := by decide) (hdl : DecOk o l := by decide +kernel)
    (hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x7fe0 := by decide) (h4 : o % 4 = 0 := by decide)
    (hD : Scratch (l.flatMap Op.dst) := by decide) :
    Reach k C.E S Q :=
  kblk C.ra l hok o (dec_ops o l hdl) hr h4 hI.good hpc
    (fun T hp hpc' he => h T (hI.of_pure hp hD) hp hpc' he)

/-- One register instruction, its result given. -/
theorem cop (op : Op) (o : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure op.dst op.vdst (S b) (T b)) → (∀ b, (T b).pc = pcOf (o + 4)) →
      (∀ b, T b = execInstPure op.instr (S b)) → Reach k C.E T Q)
    (hok : op.ok = true := by decide) (hdl : decode (word o) = some op.instr := by decide +kernel)
    (hk : InK o := by decide) (hD : Scratch op.dst := by decide) :
    Reach k C.E S Q := by
  have ex := fun b => op_exec op hok (S b)
  have c := op_eff op
  refine kxp C.ra o hk op.instr (fun b => execInstPure op.instr (S b)) hdl hI.good hpc (fun b => rfl)
    (I.sp_le (hI.of_pure (fun b => (ex b).1) hD)) ?_ c.2.2 c.1 c.2.1
  exact h _ (hI.of_pure (fun b => (ex b).1) hD) (fun b => (ex b).1)
    (fun b => by rw [(ex b).2, hpc b, pcOf_add4]) (fun b => rfl)

theorem pure_setPC (s : State) (D VD : List (BitVec 5)) (x : BitVec 64) : Pure D VD s (s.setPC x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A branch to `tgt` (taken `b.cond`, `b`, `cbz`): the continuation. -/
abbrev BrK (k : State → State) (C : Ctx) (S : Bool → State) (D : List (BitVec 5)) (tgt : Nat)
    (Q : (Bool → State) → Prop) : Prop :=
  ∀ T, I C T → (∀ b, Pure D [] (S b) (T b)) → (∀ b, (T b).pstate = (S b).pstate) →
    (∀ b, (T b).pc = pcOf tgt) → Reach k C.E T Q

theorem cjump (o tgt : Nat) (i : Instr) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hx : ∀ b, execInstPure i (S b) = (S b).setPC (pcOf tgt))
    (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some i) (hk : InK o)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) : Reach k C.E S Q := by
  have hT : I C (fun b => (S b).setPC (pcOf tgt)) := hI.of_pure (fun b => pure_setPC _ [] [] _) (by decide)
  exact kxp C.ra o hk i _ hdl hI.good hpc hx (I.sp_le hT)
    (h _ hT (fun b => pure_setPC _ _ _ _) (fun b => rfl) (fun b => rfl)) hi hcov hbase

theorem cbt (o tgt : Nat) (c : CondCode) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hc : ∀ b, ConditionHolds c (S b).pstate = true)
    (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.bCond c off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q :=
  cjump o tgt _ hI hpc (fun b => by simp only [execInstPure, hc b, if_true, hpc b, ht]) h hdl hk
    (by simp) rfl (fun _ _ => rfl)

theorem cbn (o : Nat) (c : CondCode) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hc : ∀ b, ConditionHolds c (S b).pstate = false)
    (h : BrK k C S [] (o + 4) Q)
    (hdl : decode (word o) = some (.bCond c off) := by decide +kernel) (hk : InK o := by decide) :
    Reach k C.E S Q :=
  cjump o (o + 4) _ hI hpc (fun b => by
    simp only [execInstPure, hc b, Bool.false_eq_true, if_false, CpuState.advancePC, hpc b,
      pcOf_add4]; rfl) h hdl hk (by simp) rfl (fun _ _ => rfl)

theorem cb (o tgt : Nat) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.b off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q :=
  cjump o tgt _ hI hpc (fun b => by simp only [execInstPure, hpc b, ht]) h hdl hk
    (by simp) rfl (fun _ _ => rfl)

/-- `cbz`/`cbnz` taken (`cbz` iff `nz = false`). -/
theorem ccbt (o tgt : Nat) (nz : Bool) (n : BitVec 5) (off : BitVec 64) (v : BitVec 64) {S : Bool → State}
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hv : ∀ b, (S b).regs.read n = v) (hz : (v == 0#64) = !nz) (h : BrK k C S [] tgt Q)
    (hdl : decode (word o) = some (.cbz .W64 nz (.gpr n) off) := by decide +kernel)
    (hk : InK o := by decide) (ht : pcOf o + off = pcOf tgt := by decide)
    (hn : n ≠ 31#5 := by decide) : Reach k C.E S Q := by
  refine cjump o tgt _ hI hpc (fun b => ?_) h hdl hk (by simp) rfl (fun _ _ => rfl)
  have e : (S b).readReg .W64 (.gpr n) = v := (rr (S b) n hn).trans (hv b)
  cases nz
  · simp only [execInstPure, e, hz, Bool.not_false, if_true, hpc b, ht]; simp
  · simp only [execInstPure, e, hz, Bool.not_true, if_true, hpc b, ht]; simp

theorem ccbn (o : Nat) (nz : Bool) (n : BitVec 5) (off : BitVec 64) (v : BitVec 64) {S : Bool → State}
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hv : ∀ b, (S b).regs.read n = v) (hz : (v == 0#64) = nz) (h : BrK k C S [] (o + 4) Q)
    (hdl : decode (word o) = some (.cbz .W64 nz (.gpr n) off) := by decide +kernel)
    (hk : InK o := by decide) (hn : n ≠ 31#5 := by decide) : Reach k C.E S Q := by
  refine cjump o (o + 4) _ hI hpc (fun b => ?_) h hdl hk (by simp) rfl (fun _ _ => rfl)
  have e : (S b).readReg .W64 (.gpr n) = v := (rr (S b) n hn).trans (hv b)
  cases nz
  · simp only [execInstPure, e, hz, Bool.false_eq_true, if_false, CpuState.advancePC, hpc b,
      pcOf_add4]; rfl
  · simp only [execInstPure, e, hz, bne_self_eq_false, Bool.false_eq_true, if_false,
      CpuState.advancePC, hpc b, pcOf_add4]; rfl

/-- `bl`: `x30` gets the return address. -/
theorem cbl (o tgt : Nat) (off : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure [30#5] [] (S b) (T b)) → (∀ b, (T b).regs.read 30 = pcOf (o + 4)) →
      (∀ b, (T b).pc = pcOf tgt) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.bl off) := by decide +kernel) (hk : InK o := by decide)
    (ht : pcOf o + off = pcOf tgt := by decide) : Reach k C.E S Q := by
  let T := fun b => ((S b).writeReg64 Reg.lr (pcOf (o + 4))).setPC (pcOf tgt)
  have hp : ∀ b, Pure [30#5] [] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ 30#5 := by simpa using hj
      simp [T, CpuState.setPC, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write, this],
      fun _ _ => rfl⟩
  have hT : I C T := hI.of_pure hp (by decide)
  refine kxp C.ra o hk _ T hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => rfl)) (by simp) rfl (fun _ _ => rfl)
  · simp only [execInstPure, hpc b, ht, pcOf_add4, T]
  · simp [T, CpuState.setPC, CpuState.writeReg64, Reg.lr, RegFile.read, RegFile.write]

/-- `ret` to a known address `r` (not the caller's: inside the kernel). -/
theorem cret (o : Nat) (r : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o) (hr : ∀ b, (S b).regs.read 30 = r)
    (h : ∀ T, I C T → (∀ b, Pure [] [] (S b) (T b)) → (∀ b, (T b).pc = r) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ret (.gpr 30#5)) := by decide +kernel) (hk : InK o := by decide) :
    Reach k C.E S Q := by
  have hT : I C (fun b => (S b).setPC r) := hI.of_pure (fun b => pure_setPC _ [] [] _) (by decide)
  refine kxp C.ra o hk _ _ hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h _ hT (fun b => pure_setPC _ _ _ _) (fun b => rfl)) (by simp) rfl (fun _ _ => rfl)
  simp only [execInstPure, CpuState.readReg64]
  exact congrArg _ (hr b)

end

end Q794O
end

section
/-! # q794 open kernel: the register-only blocks (generated by gen/code.py) -/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q794O

def p5914 : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p5914_dec : DecOk 0x5914 p5914 := by decide +kernel
theorem p5914_len : 0x5914 + 4 * p5914.length = 0x5988 := rfl

def p5994 : List Op := [.veor 20#5 20#5 20#5]
theorem p5994_dec : DecOk 0x5994 p5994 := by decide +kernel
theorem p5994_len : 0x5994 + 4 * p5994.length = 0x5998 := rfl

def p599c : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p599c_dec : DecOk 0x599c p599c := by decide +kernel
theorem p599c_len : 0x599c + 4 * p599c.length = 0x59a0 := rfl

def p59a4 : List Op := [.ins 20#5 11#5 1#5]
theorem p59a4_dec : DecOk 0x59a4 p59a4 := by decide +kernel
theorem p59a4_len : 0x59a4 + 4 * p59a4.length = 0x59a8 := rfl

def p59b0 : List Op := [.umov0 11#5 20#5, .umov1 12#5 20#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]
theorem p59b0_dec : DecOk 0x59b0 p59b0 := by decide +kernel
theorem p59b0_len : 0x59b0 + 4 * p59b0.length = 0x5a2c := rfl

def p6bd8 : List Op := [.nop]
theorem p6bd8_dec : DecOk 0x6bd8 p6bd8 := by decide +kernel
theorem p6bd8_len : 0x6bd8 + 4 * p6bd8.length = 0x6bdc := rfl

def p6c08 : List Op := [.vorr 0#5 24#5 24#5, .vorr 5#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 15#5 30#5 30#5]
theorem p6c08_dec : DecOk 0x6c08 p6c08 := by decide +kernel
theorem p6c08_len : 0x6c08 + 4 * p6c08.length = 0x6c18 := rfl

def p6c1c : List Op := [.nop]
theorem p6c1c_dec : DecOk 0x6c1c p6c1c := by decide +kernel
theorem p6c1c_len : 0x6c1c + 4 * p6c1c.length = 0x6c20 := rfl

def p6c20 : List Op := [.vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 12#4, .vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 4#4]
theorem p6c20_dec : DecOk 0x6c20 p6c20 := by decide +kernel

def p6cb0 : List Op := [.vadd 0#5 0#5 24#5, .vadd 5#5 5#5 28#5, .vand 0#5 0#5 27#5, .umov0 16#5 0#5, .umov1 17#5 0#5, .vorr 27#5 5#5 5#5]
theorem p6cb0_dec : DecOk 0x6cb0 p6cb0 := by decide +kernel
theorem p6cb0_len : 0x6cb0 + 4 * p6cb0.length = 0x6cc8 := rfl

def p6cd8 : List Op := [.nop]
theorem p6cd8_dec : DecOk 0x6cd8 p6cd8 := by decide +kernel
theorem p6cd8_len : 0x6cd8 + 4 * p6cd8.length = 0x6cdc := rfl

def p6ce4 : List Op := [.vorr 4#5 24#5 24#5]
theorem p6ce4_dec : DecOk 0x6ce4 p6ce4 := by decide +kernel
theorem p6ce4_len : 0x6ce4 + 4 * p6ce4.length = 0x6ce8 := rfl

def p6cec : List Op := [.vorr 9#5 28#5 28#5]
theorem p6cec_dec : DecOk 0x6cec p6cec := by decide +kernel
theorem p6cec_len : 0x6cec + 4 * p6cec.length = 0x6cf0 := rfl

def p6cf4 : List Op := [.vorr 14#5 29#5 29#5]
theorem p6cf4_dec : DecOk 0x6cf4 p6cf4 := by decide +kernel
theorem p6cf4_len : 0x6cf4 + 4 * p6cf4.length = 0x6cf8 := rfl

def p6d00 : List Op := [.vadd 15#5 15#5 25#5, .vorr 19#5 30#5 30#5, .veor 20#5 20#5 20#5, .vnot 21#5 20#5, .vsub 21#5 25#5 21#5, .ext 20#5 21#5 20#5 12#4, .vadd 19#5 19#5 20#5]
theorem p6d00_dec : DecOk 0x6d00 p6d00 := by decide +kernel
theorem p6d00_len : 0x6d00 + 4 * p6d00.length = 0x6d1c := rfl

def p6d34 : List Op := [.nop, .nop, .nop]
theorem p6d34_dec : DecOk 0x6d34 p6d34 := by decide +kernel
theorem p6d34_len : 0x6d34 + 4 * p6d34.length = 0x6d40 := rfl

def p6db8 : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 9#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 18#5 18#5, .rev32 19#5 19#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .veor 8#5 8#5 13#5, .veor 9#5 9#5 14#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 9#5, .sli12 8#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .vadd 3#5 3#5 7#5, .vadd 4#5 4#5 8#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .veor 18#5 18#5 3#5, .veor 19#5 19#5 4#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 18#5 18#5 26#5, .tbl 19#5 19#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .vadd 13#5 13#5 18#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 14#5, .ushr25 9#5 8#5, .sli7 9#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 9#5 9#5 9#5 4#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 12#4]
theorem p6db8_dec : DecOk 0x6db8 p6db8 := by decide +kernel
theorem p6db8_len : 0x6db8 + 4 * p6db8.length = 0x6edc := rfl

def p6ee0 : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .vadd 0#5 0#5 6#5, .vadd 1#5 1#5 7#5, .vadd 2#5 2#5 8#5, .vadd 3#5 3#5 5#5, .vadd 4#5 4#5 9#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .rev32 18#5 18#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .rev32 19#5 19#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 6#5 6#5 12#5, .veor 7#5 7#5 13#5, .veor 8#5 8#5 10#5, .veor 5#5 5#5 11#5, .veor 9#5 9#5 14#5, .ushr20 20#5 6#5, .sli12 20#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .ushr20 7#5 8#5, .sli12 7#5 8#5, .ushr20 8#5 5#5, .sli12 8#5 5#5, .ushr20 5#5 9#5, .sli12 5#5 9#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .vadd 3#5 3#5 8#5, .vadd 4#5 4#5 5#5, .veor 18#5 18#5 0#5, .veor 15#5 15#5 1#5, .veor 16#5 16#5 2#5, .veor 17#5 17#5 3#5, .veor 19#5 19#5 4#5, .tbl 18#5 18#5 26#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .tbl 19#5 19#5 26#5, .vadd 12#5 12#5 18#5, .vadd 13#5 13#5 15#5, .vadd 10#5 10#5 16#5, .vadd 11#5 11#5 17#5, .vadd 14#5 14#5 19#5, .veor 20#5 20#5 12#5, .veor 6#5 6#5 13#5, .veor 7#5 7#5 10#5, .veor 8#5 8#5 11#5, .veor 5#5 5#5 14#5, .ushr25 9#5 5#5, .sli7 9#5 5#5, .ushr25 5#5 8#5, .sli7 5#5 8#5, .ushr25 8#5 7#5, .sli7 8#5 7#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 20#5, .sli7 6#5 20#5, .ext 9#5 9#5 9#5 12#4, .ext 14#5 14#5 14#5 8#4, .ext 19#5 19#5 19#5 4#4]

def p7088 : List Op := [.veor 20#5 20#5 20#5, .vnot 21#5 20#5, .vsub 21#5 25#5 21#5, .ext 20#5 21#5 20#5 12#4, .vadd 19#5 19#5 20#5, .vadd 15#5 15#5 25#5, .movz 11#5 5#16, .dup 20#5 11#5, .vadd 25#5 25#5 20#5, .zip1s 20#5 0#5 1#5, .zip2s 21#5 0#5 1#5, .zip1s 22#5 2#5 3#5, .zip2s 23#5 2#5 3#5, .zip1d 0#5 20#5 22#5, .zip2d 1#5 20#5 22#5, .zip1d 2#5 21#5 23#5, .zip2d 3#5 21#5 23#5, .zip1s 20#5 5#5 6#5, .zip2s 21#5 5#5 6#5, .zip1s 22#5 7#5 8#5, .zip2s 23#5 7#5 8#5, .zip1d 5#5 20#5 22#5, .zip2d 6#5 20#5 22#5, .zip1d 7#5 21#5 23#5, .zip2d 8#5 21#5 23#5, .zip1s 20#5 10#5 11#5, .zip2s 21#5 10#5 11#5, .zip1s 22#5 12#5 13#5, .zip2s 23#5 12#5 13#5, .zip1d 10#5 20#5 22#5, .zip2d 11#5 20#5 22#5, .zip1d 12#5 21#5 23#5, .zip2d 13#5 21#5 23#5, .zip1s 20#5 15#5 16#5, .zip2s 21#5 15#5 16#5, .zip1s 22#5 17#5 18#5, .zip2s 23#5 17#5 18#5, .zip1d 15#5 20#5 22#5, .zip2d 16#5 20#5 22#5, .zip1d 17#5 21#5 23#5, .zip2d 18#5 21#5 23#5, .vadd 0#5 0#5 24#5, .vadd 5#5 5#5 28#5, .vadd 10#5 10#5 29#5, .vadd 15#5 15#5 30#5, .vadd 1#5 1#5 24#5, .vadd 6#5 6#5 28#5, .vadd 11#5 11#5 29#5, .vadd 16#5 16#5 30#5, .vadd 2#5 2#5 24#5, .vadd 7#5 7#5 28#5, .vadd 12#5 12#5 29#5, .vadd 17#5 17#5 30#5, .vadd 3#5 3#5 24#5, .vadd 8#5 8#5 28#5, .vadd 13#5 13#5 29#5, .vadd 18#5 18#5 30#5, .vadd 4#5 4#5 24#5, .vadd 9#5 9#5 28#5, .vadd 14#5 14#5 29#5, .vadd 19#5 19#5 30#5]
theorem p7088_dec : DecOk 0x7088 p7088 := by decide +kernel
theorem p7088_len : 0x7088 + 4 * p7088.length = 0x717c := rfl

def p7180 : List Op := [.veor 20#5 20#5 0#5, .veor 21#5 21#5 5#5, .veor 22#5 22#5 10#5, .veor 23#5 23#5 15#5]
theorem p7180_dec : DecOk 0x7180 p7180 := by decide +kernel

def p7198 : List Op := [.veor 20#5 20#5 1#5, .veor 21#5 21#5 6#5, .veor 22#5 22#5 11#5, .veor 23#5 23#5 16#5]
theorem p7198_dec : DecOk 0x7198 p7198 := by decide +kernel

def p71b0 : List Op := [.veor 20#5 20#5 2#5, .veor 21#5 21#5 7#5, .veor 22#5 22#5 12#5, .veor 23#5 23#5 17#5]
theorem p71b0_dec : DecOk 0x71b0 p71b0 := by decide +kernel

def p71c8 : List Op := [.vorr 0#5 3#5 3#5, .vorr 5#5 8#5 8#5, .vorr 10#5 13#5 13#5, .vorr 15#5 18#5 18#5]
theorem p71c8_dec : DecOk 0x71c8 p71c8 := by decide +kernel
theorem p71c8_len : 0x71c8 + 4 * p71c8.length = 0x71d8 := rfl

def p71e4 : List Op := [.veor 20#5 20#5 3#5, .veor 21#5 21#5 8#5, .veor 22#5 22#5 13#5, .veor 23#5 23#5 18#5]
theorem p71e4_dec : DecOk 0x71e4 p71e4 := by decide +kernel

def p71fc : List Op := [.vorr 0#5 4#5 4#5, .vorr 5#5 9#5 9#5, .vorr 10#5 14#5 14#5, .vorr 15#5 19#5 19#5]
theorem p71fc_dec : DecOk 0x71fc p71fc := by decide +kernel
theorem p71fc_len : 0x71fc + 4 * p71fc.length = 0x720c := rfl

def p7218 : List Op := [.veor 20#5 20#5 4#5, .veor 21#5 21#5 9#5, .veor 22#5 22#5 14#5, .veor 23#5 23#5 19#5]
theorem p7218_dec : DecOk 0x7218 p7218 := by decide +kernel

def p724c : List Op := [.vorr 0#5 24#5 24#5, .vorr 1#5 24#5 24#5, .vorr 2#5 24#5 24#5, .vorr 5#5 28#5 28#5, .vorr 6#5 28#5 28#5, .vorr 7#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 11#5 29#5 29#5, .vorr 12#5 29#5 29#5, .vorr 15#5 30#5 30#5, .vorr 16#5 30#5 30#5, .vorr 17#5 30#5 30#5, .veor 23#5 23#5 23#5, .veor 21#5 21#5 21#5, .insE 23#5 25#5 4#5 0#4, .ins 21#5 15#5 8#5, .vadd 22#5 23#5 21#5, .vadd 21#5 22#5 21#5, .vadd 15#5 15#5 21#5, .vadd 16#5 16#5 23#5, .vadd 17#5 17#5 22#5]
theorem p724c_dec : DecOk 0x724c p724c := by decide +kernel
theorem p724c_len : 0x724c + 4 * p724c.length = 0x72a0 := rfl

def p732c : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 6#5 6#5 6#5 4#4, .ext 7#5 7#5 7#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 12#4, .ext 16#5 16#5 16#5 12#4, .ext 17#5 17#5 17#5 12#4, .vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 6#5 6#5 6#5 12#4, .ext 7#5 7#5 7#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 4#4, .ext 16#5 16#5 16#5 4#4, .ext 17#5 17#5 17#5 4#4]
theorem p732c_dec : DecOk 0x732c p732c := by decide +kernel
theorem p732c_len : 0x732c + 4 * p732c.length = 0x74c4 := rfl

def p7558 : List Op := [.vadd 0#5 0#5 24#5, .vadd 1#5 1#5 24#5, .vadd 2#5 2#5 24#5, .vadd 5#5 5#5 28#5, .vadd 6#5 6#5 28#5, .vadd 7#5 7#5 28#5, .vadd 10#5 10#5 29#5, .vadd 11#5 11#5 29#5, .vadd 12#5 12#5 29#5, .vadd 15#5 15#5 30#5, .vadd 16#5 16#5 30#5, .vadd 17#5 17#5 30#5, .vadd 15#5 15#5 21#5, .vadd 16#5 16#5 23#5, .vadd 17#5 17#5 22#5]
theorem p7558_dec : DecOk 0x7558 p7558 := by decide +kernel
theorem p7558_len : 0x7558 + 4 * p7558.length = 0x7594 := rfl

def p7598 : List Op := [.veor 20#5 20#5 1#5, .veor 21#5 21#5 6#5, .veor 22#5 22#5 11#5, .veor 23#5 23#5 16#5]
theorem p7598_dec : DecOk 0x7598 p7598 := by decide +kernel

def p75b0 : List Op := [.veor 20#5 20#5 2#5, .veor 21#5 21#5 7#5, .veor 22#5 22#5 12#5, .veor 23#5 23#5 17#5]
theorem p75b0_dec : DecOk 0x75b0 p75b0 := by decide +kernel

def p75cc : List Op := [.vorr 0#5 24#5 24#5, .vorr 1#5 24#5 24#5, .vorr 5#5 28#5 28#5, .vorr 6#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 11#5 29#5 29#5, .vorr 15#5 30#5 30#5, .vorr 16#5 30#5 30#5, .veor 23#5 23#5 23#5, .veor 22#5 22#5 22#5, .insE 23#5 25#5 4#5 0#4, .ins 22#5 15#5 8#5, .vadd 22#5 22#5 23#5, .vadd 15#5 15#5 22#5, .vadd 16#5 16#5 23#5]
theorem p75cc_dec : DecOk 0x75cc p75cc := by decide +kernel
theorem p75cc_len : 0x75cc + 4 * p75cc.length = 0x7608 := rfl

def p7610 : List Op := [.vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 12#4, .vadd 1#5 1#5 6#5, .veor 16#5 16#5 1#5, .rev32 16#5 16#5, .vadd 11#5 11#5 16#5, .veor 6#5 6#5 11#5, .ushr20 20#5 6#5, .sli12 20#5 6#5, .vadd 1#5 1#5 20#5, .veor 16#5 16#5 1#5, .tbl 16#5 16#5 26#5, .vadd 11#5 11#5 16#5, .veor 20#5 20#5 11#5, .ushr25 6#5 20#5, .sli7 6#5 20#5, .ext 6#5 6#5 6#5 4#4, .ext 11#5 11#5 11#5 8#4, .ext 16#5 16#5 16#5 12#4, .vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 4#4, .vadd 1#5 1#5 6#5, .veor 16#5 16#5 1#5, .rev32 16#5 16#5, .vadd 11#5 11#5 16#5, .veor 6#5 6#5 11#5, .ushr20 20#5 6#5, .sli12 20#5 6#5, .vadd 1#5 1#5 20#5, .veor 16#5 16#5 1#5, .tbl 16#5 16#5 26#5, .vadd 11#5 11#5 16#5, .veor 20#5 20#5 11#5, .ushr25 6#5 20#5, .sli7 6#5 20#5, .ext 6#5 6#5 6#5 12#4, .ext 11#5 11#5 11#5 8#4, .ext 16#5 16#5 16#5 4#4]
theorem p7610_dec : DecOk 0x7610 p7610 := by decide +kernel

def p77ac : List Op := [.vadd 0#5 0#5 24#5, .vadd 1#5 1#5 24#5, .vadd 5#5 5#5 28#5, .vadd 6#5 6#5 28#5, .vadd 10#5 10#5 29#5, .vadd 11#5 11#5 29#5, .vadd 15#5 15#5 30#5, .vadd 16#5 16#5 30#5, .vadd 15#5 15#5 22#5, .vadd 16#5 16#5 23#5]
theorem p77ac_dec : DecOk 0x77ac p77ac := by decide +kernel
theorem p77ac_len : 0x77ac + 4 * p77ac.length = 0x77d4 := rfl

def p77d8 : List Op := [.veor 20#5 20#5 1#5, .veor 21#5 21#5 6#5, .veor 22#5 22#5 11#5, .veor 23#5 23#5 16#5]
theorem p77d8_dec : DecOk 0x77d8 p77d8 := by decide +kernel

def p77f4 : List Op := [.vorr 0#5 24#5 24#5, .vorr 5#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 15#5 30#5 30#5, .veor 23#5 23#5 23#5, .insE 23#5 25#5 4#5 0#4, .vadd 15#5 15#5 23#5]
theorem p77f4_dec : DecOk 0x77f4 p77f4 := by decide +kernel
theorem p77f4_len : 0x77f4 + 4 * p77f4.length = 0x7810 := rfl

def p7818 : List Op := [.vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 12#4, .vadd 0#5 0#5 5#5, .veor 15#5 15#5 0#5, .rev32 15#5 15#5, .vadd 10#5 10#5 15#5, .veor 5#5 5#5 10#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .vadd 0#5 0#5 20#5, .veor 15#5 15#5 0#5, .tbl 15#5 15#5 26#5, .vadd 10#5 10#5 15#5, .veor 20#5 20#5 10#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 15#5 15#5 15#5 4#4]
theorem p7818_dec : DecOk 0x7818 p7818 := by decide +kernel

def p792c : List Op := [.vadd 0#5 0#5 24#5, .vadd 5#5 5#5 28#5, .vadd 10#5 10#5 29#5, .vadd 15#5 15#5 30#5, .vadd 15#5 15#5 23#5]
theorem p792c_dec : DecOk 0x792c p792c := by decide +kernel
theorem p792c_len : 0x792c + 4 * p792c.length = 0x7940 := rfl

def p794c : List Op := [.veor 20#5 20#5 0#5]
theorem p794c_dec : DecOk 0x794c p794c := by decide +kernel
theorem p794c_len : 0x794c + 4 * p794c.length = 0x7950 := rfl

def p7954 : List Op := [.vorr 0#5 5#5 5#5, .vorr 5#5 10#5 10#5, .vorr 10#5 15#5 15#5]
theorem p7954_dec : DecOk 0x7954 p7954 := by decide +kernel
theorem p7954_len : 0x7954 + 4 * p7954.length = 0x7960 := rfl

def p7980 : List Op := [.ext 20#5 20#5 20#5 15#4]
theorem p7980_dec : DecOk 0x7980 p7980 := by decide +kernel
theorem p7980_len : 0x7980 + 4 * p7980.length = 0x7984 := rfl

def p7a1c : List Op := [.umovb 11#5 20#5]
theorem p7a1c_dec : DecOk 0x7a1c p7a1c := by decide +kernel
theorem p7a1c_len : 0x7a1c + 4 * p7a1c.length = 0x7a20 := rfl

def p7a24 : List Op := [.ext 20#5 20#5 20#5 1#4]
theorem p7a24_dec : DecOk 0x7a24 p7a24 := by decide +kernel
theorem p7a24_len : 0x7a24 + 4 * p7a24.length = 0x7a28 := rfl

def p7a30 : List Op := [.umov0 11#5 31#5, .umov1 12#5 31#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5, .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5, .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5, .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5, .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64, .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5, .adcs 9#5 9#5 12#5, .adcz 10#5 10#5, .neg 12#5 15#5, .orrz 13#5 0x0000000000000003#64, .addsi 11#5 8#5 5#12, .sbcs 12#5 9#5 12#5, .sbcs 13#5 10#5 13#5, .csel 8#5 11#5 8#5 .CS, .csel 9#5 12#5 9#5 .CS, .csel 10#5 13#5 10#5 .CS, .umov0 11#5 27#5, .umov1 12#5 27#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5]
theorem p7a30_dec : DecOk 0x7a30 p7a30 := by decide +kernel
theorem p7a30_len : 0x7a30 + 4 * p7a30.length = 0x7ae0 := rfl

def p7b3c : List Op := [.vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 4#4, .ext 6#5 6#5 6#5 4#4, .ext 7#5 7#5 7#5 4#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 12#4, .ext 16#5 16#5 16#5 12#4, .ext 17#5 17#5 17#5 12#4, .vadd 0#5 0#5 5#5, .vadd 1#5 1#5 6#5, .vadd 2#5 2#5 7#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .rev32 15#5 15#5, .rev32 16#5 16#5, .rev32 17#5 17#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 5#5 5#5 10#5, .veor 6#5 6#5 11#5, .veor 7#5 7#5 12#5, .ushr20 20#5 5#5, .sli12 20#5 5#5, .ushr20 5#5 6#5, .sli12 5#5 6#5, .ushr20 6#5 7#5, .sli12 6#5 7#5, .vadd 0#5 0#5 20#5, .vadd 1#5 1#5 5#5, .vadd 2#5 2#5 6#5, .veor 15#5 15#5 0#5, .veor 16#5 16#5 1#5, .veor 17#5 17#5 2#5, .tbl 15#5 15#5 26#5, .tbl 16#5 16#5 26#5, .tbl 17#5 17#5 26#5, .vadd 10#5 10#5 15#5, .vadd 11#5 11#5 16#5, .vadd 12#5 12#5 17#5, .veor 20#5 20#5 10#5, .veor 5#5 5#5 11#5, .veor 6#5 6#5 12#5, .ushr25 7#5 6#5, .sli7 7#5 6#5, .ushr25 6#5 5#5, .sli7 6#5 5#5, .ushr25 5#5 20#5, .sli7 5#5 20#5, .ext 5#5 5#5 5#5 12#4, .ext 6#5 6#5 6#5 12#4, .ext 7#5 7#5 7#5 12#4, .ext 10#5 10#5 10#5 8#4, .ext 11#5 11#5 11#5 8#4, .ext 12#5 12#5 12#5 8#4, .ext 15#5 15#5 15#5 4#4, .ext 16#5 16#5 16#5 4#4, .ext 17#5 17#5 17#5 4#4]
theorem p7b3c_dec : DecOk 0x7b3c p7b3c := by decide +kernel

def p7cdc : List Op := [.vadd 0#5 0#5 24#5, .vadd 1#5 1#5 24#5, .vadd 2#5 2#5 24#5, .vadd 5#5 5#5 28#5, .vadd 6#5 6#5 28#5, .vadd 7#5 7#5 28#5, .vadd 10#5 10#5 29#5, .vadd 11#5 11#5 29#5, .vadd 30#5 30#5 25#5, .vadd 15#5 15#5 30#5, .vadd 30#5 30#5 25#5, .vadd 16#5 16#5 30#5, .vand 2#5 2#5 27#5, .umov0 16#5 2#5, .umov1 17#5 2#5, .vorr 27#5 7#5 7#5]
theorem p7cdc_dec : DecOk 0x7cdc p7cdc := by decide +kernel
theorem p7cdc_len : 0x7cdc + 4 * p7cdc.length = 0x7d1c := rfl

def p7f34 : List Op := [.vorr 0#5 1#5 1#5, .vorr 5#5 6#5 6#5, .vorr 10#5 11#5 11#5, .vorr 15#5 16#5 16#5]
theorem p7f34_dec : DecOk 0x7f34 p7f34 := by decide +kernel
theorem p7f34_len : 0x7f34 + 4 * p7f34.length = 0x7f44 := rfl

end Q794O
end

section
/-!
# q794 open kernel: loads and stores under the invariant

Adapted from `Q794S.MemSteps`; every step also reports the vector registers kept and, where the
open proof needs them, the values loaded and the bytes stored.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- Only registers outside `D` and vector registers outside `VD` are kept (memory may change). -/
structure Keep (D VD : List (BitVec 5)) (s t : State) : Prop where
  regs : ∀ j, j ∉ D → t.regs.read j = s.regs.read j
  vregs : ∀ j, j ∉ VD → t.vregs.read j = s.vregs.read j

theorem Pure.keep {D VD : List (BitVec 5)} {s t : State} (h : Pure D VD s t) : Keep D VD s t :=
  ⟨h.regs, h.vregs⟩

theorem Keep.trans {D D' VD VD' : List (BitVec 5)} {s t u : State} (h : Keep D VD s t)
    (g : Keep D' VD' t u) : Keep (D ++ D') (VD ++ VD') s u :=
  ⟨fun j hj => by
    rw [g.regs j (fun h' => hj (List.mem_append_right _ h')),
      h.regs j (fun h' => hj (List.mem_append_left _ h'))],
   fun j hj => by
    rw [g.vregs j (fun h' => hj (List.mem_append_right _ h')),
      h.vregs j (fun h' => hj (List.mem_append_left _ h'))]⟩

theorem Keep.mono {D D' VD VD' : List (BitVec 5)} {s t : State} (h : Keep D VD s t)
    (hs : ∀ j ∈ D, j ∈ D') (hv : ∀ j ∈ VD, j ∈ VD') : Keep D' VD' s t :=
  ⟨fun j hj => h.regs j (fun h' => hj (hs j h')), fun j hj => h.vregs j (fun h' => hj (hv j h'))⟩

/-- The `n` addresses from `ea` (modulo `2^64`). -/
def InSeg (ea : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = ea + BitVec.ofNat 64 i

theorem simdLoadRegs_eq (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      ∃ X, simdLoadRegs sz m k vt ea s = { s with vregs := X } := by
  intro k
  induction k with
  | zero => intro vt ea s; exact ⟨s.vregs, rfl⟩
  | succ k ih =>
    intro vt ea s
    obtain ⟨X, hX⟩ := ih (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact ⟨X, by rw [simdLoadRegs, hX]; rfl⟩

theorem vt_add_succ (vt : BitVec 5) (i : Nat) : vt + 1#5 + BitVec.ofNat 5 i = vt + BitVec.ofNat 5 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; rw [show (1#5 : BitVec 5) = BitVec.ofNat 5 1 from rfl, ← BitVec.ofNat_add,
    Nat.add_comm]

theorem simdLoadRegs_other (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) (j : BitVec 5),
      (∀ i, i < k → j ≠ vt + BitVec.ofNat 5 i) →
      (simdLoadRegs .Q128 m k vt ea s).vregs.read j = s.vregs.read j := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro vt ea s j hj
    rw [simdLoadRegs, ih (vt + 1#5) _ _ j (fun i hi => by rw [vt_add_succ]; exact hj (i + 1) (by omega))]
    have : j ≠ vt := by have := hj 0 (by omega); simpa using this
    simp [CpuState.writeVReg128, VRegFile.read, VRegFile.write, this]

theorem simdLoadRegs_val (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) (i : Nat), i < k → k ≤ 32 →
      (simdLoadRegs .Q128 m k vt ea s).vregs.read (vt + BitVec.ofNat 5 i) =
        m.read128 (ea + BitVec.ofNat 64 (16 * i)) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro vt ea s i hi hk
    rw [simdLoadRegs]
    rcases i with _ | i
    · rw [simdLoadRegs_other m k _ _ _ _ (fun i' hi' => ?_)]
      · simp [CpuState.writeVReg128, VRegFile.read, VRegFile.write, SimdMemSize.bytes,
          Mem.readSimdSized]
      · rw [vt_add_succ]; intro e
        have := congrArg BitVec.toNat e
        simp [BitVec.toNat_add] at this; omega
    · rw [← vt_add_succ vt i, ih (vt + 1#5) _ _ i (by omega) (by omega)]
      congr 1
      rw [BitVec.add_assoc, show (BitVec.ofNat 64 SimdMemSize.Q128.bytes : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        ← BitVec.ofNat_add]
      congr 2; omega

theorem wrote_store (A : BitVec 64 → Prop) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      (∀ i, i < 16 * k → A (ea + BitVec.ofNat 64 i)) → RwN m ea (16 * k) →
      Wrote A m (simdStoreRegs .Q128 rd k vt ea m) := by
  intro k
  induction k with
  | zero => intro vt ea m _ _; exact Wrote.refl A m
  | succ k ih =>
    intro vt ea m hA hR
    have w0 : Wrote A m (m.write64 ea ((rd vt).extractLsb' 0 64)) :=
      Wrote.w64 _ (fun i hi => hA i (by omega)) (fun i hi => hR i (by omega))
    have h8 : ∀ i, i < 8 → A (ea + 8#64 + BitVec.ofNat 64 i) ∧ IsRw m (ea + 8#64 + BitVec.ofNat 64 i) :=
      fun i hi => by
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
          rw [BitVec.ofNat_add]]
        exact ⟨hA _ (by omega), hR _ (by omega)⟩
    have w1 : Wrote A m ((m.write64 ea ((rd vt).extractLsb' 0 64)).write64 (ea + 8#64)
        ((rd vt).extractLsb' 64 64)) :=
      w0.trans (Wrote.w64 _ (fun i hi => (h8 i hi).1) (fun i hi => w0.isRw (h8 i hi).2))
    have e16 : ea + BitVec.ofNat 64 (SimdMemSize.Q128).bytes = ea + 16#64 := rfl
    have hA' : ∀ i, i < 16 * k → A (ea + 16#64 + BitVec.ofNat 64 i) := fun i hi => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
        rw [BitVec.ofNat_add]]
      exact hA _ (by omega)
    have hR' : RwN m (ea + 16#64) (16 * k) := fun i hi => by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (16 + i) by
        rw [BitVec.ofNat_add]]
      exact hR _ (by omega)
    rw [simdStoreRegs, e16]
    exact w1.trans (ih (vt + 1#5) (ea + 16#64) _ hA' (w1.rwN hR'))

/-- `Pure` without the memory. -/
structure PureR (D : List (BitVec 5)) (s t : State) : Prop where
  sp : t.sp = s.sp
  status : t.status = s.status
  dit : t.dit = s.dit
  tp : t.tpidrEl0 = s.tpidrEl0
  fpsr : t.fpsr = s.fpsr
  excl : t.exclFails = s.exclFails
  os : t.os = s.os
  regs : ∀ j, j ∉ D → t.regs.read j = s.regs.read j

theorem InvB.of_pureR {P : Pub} {E : State} {M1 : Memory} {s t : State} (h : InvB P E M1 s)
    {D : List (BitVec 5)} (hp : PureR D s t) (hD : Scratch D) (hw : Wrote (OutB P) s.mem t.mem) :
    InvB P E M1 t := by
  refine ⟨hp.status.trans h.status, hp.dit.trans h.dit, hp.tp.trans h.tp, hp.fpsr.trans h.fpsr,
    hp.excl.trans h.excl, hp.os.trans h.os, hp.sp.trans h.sp, h.w2.trans hw, fun i h1 h2 h3 => ?_⟩
  rw [hp.regs i (fun hi => by have := hD i hi; omega)]
  exact h.hi i h1 h2 h3

theorem rd64 (s : State) (j : BitVec 5) (h : j ≠ 31#5) : s.readReg64 (.gpr j) = s.regs.read j := by
  simp [CpuState.readReg64, h]

theorem canRead_split {m : Memory} {ea : BitVec 64} (h : ∀ i, i < 16 → IsReadable m (ea + BitVec.ofNat 64 i)) :
    m.canRead ea 8 = true ∧ m.canRead (ea + 8#64) 8 = true :=
  ⟨Poly.canRead_of 8 ea fun i hi => h i (by omega), Poly.canRead_of 8 _ fun i hi => by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
      rw [BitVec.ofNat_add]]
    exact h _ (by omega)⟩

/-- The vector registers `vt, …, vt + n - 1`. -/
def vrange (vt : BitVec 5) (n : Nat) : List (BitVec 5) := (List.range n).map (fun i => vt + BitVec.ofNat 5 i)

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k` of `nregs` quadwords. -/
theorem cld1 (o nregs : Nat) (sz : BitVec 2) (rn vt rm : BitVec 5) (post : Bool) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hrd : ∀ b, ∀ i, i < nregs * 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [rn] (vrange vt nregs) (S b) (T b)) →
      (∀ b, (T b).regs.read rn = if post then ea + BitVec.ofNat 64 (nregs * 16) else ea) →
      (∀ b, ∀ i, i < nregs → (T b).vregs.read (vt + BitVec.ofNat 5 i) =
        (S b).mem.read128 (ea + BitVec.ofNat 64 (16 * i))) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLdSt1Multi true true sz nregs (.gpr rn) post rm vt) := by
      decide +kernel)
    (hrm : rm = 31#5 ∨ post = false := by decide) (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) (h32 : nregs ≤ 32 := by decide) :
    Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by
    simp [CpuState.readReg64, hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea (nregs * 16) = true := fun b =>
    (hI b).canRead (C.env b) (hrd b)
  let L := fun b => simdLoadRegs .Q128 (S b).mem nregs vt ea (S b)
  let T := fun b => (if post then ({ S b with vregs := (L b).vregs }.writeReg64 (.gpr rn) (ea + BitVec.ofNat 64 (nregs * 16))).advancePC
    else ({ S b with vregs := (L b).vregs }).advancePC)
  have hx : ∀ b, execInstPure (.simdLdSt1Multi true true sz nregs (.gpr rn) post rm vt) (S b) = T b := by
    intro b
    obtain ⟨X, hX⟩ := simdLoadRegs_eq .Q128 (S b).mem nregs vt ea (S b)
    simp only [execInstPure, checkRegSPAligned, e b, SimdMemSize.ofQ, if_true, SimdMemSize.bytes,
      cr b, Bool.not_true, Bool.false_eq_true, if_false, T, L, hX]
    cases post
    · rfl
    · rcases hrm with hrm | hrm
      · subst hrm; simp
      · cases hrm
  have hTv : ∀ b, (T b).vregs = (L b).vregs := fun b => by cases post <;> rfl
  have hp : ∀ b, Pure [rn] (vrange vt nregs) (S b) (T b) := fun b => by
    refine ⟨by cases post <;> rfl, by cases post <;> rfl, by cases post <;> rfl, by cases post <;> rfl,
      by cases post <;> rfl, by cases post <;> rfl, by cases post <;> rfl, by cases post <;> rfl,
      fun j hj => ?_, fun j hj => ?_⟩
    · have : j ≠ rn := by simpa using hj
      cases post
      · rfl
      · simp [T, CpuState.writeReg64, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
    · show (T b).vregs.read j = _
      rw [hTv b]
      refine simdLoadRegs_other _ nregs vt ea (S b) j (fun i hi e => hj ?_)
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea (nregs * 16)] T hdl (by simp) hI.good hpc hx (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b i hi => ?_) (fun b => ?_))
  · rw [← hx b]
    simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, SimdMemSize.ofQ, SimdMemSize.bytes, cr b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · cases post
    · simp [T, CpuState.advancePC, hea b]
    · simp [T, CpuState.advancePC, CpuState.writeReg64, hn, RegFile.read, RegFile.write]
  · show (T b).vregs.read _ = _
    rw [hTv b]
    exact simdLoadRegs_val _ nregs vt ea (S b) i hi h32
  · cases post <;> simp [T, CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `st1 {vt..}, [xn], #16k` of `nregs` quadwords into the output. -/
theorem cst1 (o nregs : Nat) (sz : BitVec 2) (rn vt : BitVec 5) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hout : ∀ i, i < nregs * 16 → OutB C.P (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Keep [rn] [] (S b) (T b)) →
      (∀ b, (T b).regs.read rn = ea + BitVec.ofNat 64 (nregs * 16)) →
      (∀ b, Wrote (InSeg ea (nregs * 16)) (S b).mem (T b).mem) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLdSt1Multi false true sz nregs (.gpr rn) true 31#5 vt) := by
      decide +kernel)
    (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have rw' : ∀ b, RwN (S b).mem ea (nregs * 16) := fun b =>
    (hI b).rwN (C.env b) (fun i hi => (C.env b).outA _ (hout i hi))
  have cw : ∀ b, (S b).mem.canWrite ea (nregs * 16) = true := fun b => canWrite_rw (rw' b)
  let T := fun b => execInstPure (.simdLdSt1Multi false true sz nregs (.gpr rn) true 31#5 vt) (S b)
  have hx : ∀ b, T b = (((S b).setMem (simdStoreRegs .Q128 (S b).readVReg128 nregs vt ea (S b).mem)).writeReg64
      (.gpr rn) (ea + BitVec.ofNat 64 (nregs * 16))).advancePC := fun b => by
    simp only [T, execInstPure, checkRegSPAligned, e b, SimdMemSize.ofQ, if_true, SimdMemSize.bytes,
      cw b, Bool.not_true, Bool.false_eq_true, if_false, beq_self_eq_true]
  have hp : ∀ b, PureR [rn] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    have : j ≠ rn := by simpa using hj
    simp [CpuState.writeReg64, CpuState.setMem, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hw : ∀ b, Wrote (OutB C.P) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact wrote_store _ _ nregs vt ea _ (fun i hi => hout i (by omega))
      (fun i hi => rw' b i (by omega))
  have hw' : ∀ b, Wrote (InSeg ea (nregs * 16)) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact wrote_store _ _ nregs vt ea _ (fun i hi => ⟨i, by omega, rfl⟩)
      (fun i hi => rw' b i (by omega))
  have hT : I C T := fun b => (hI b).of_pureR (hp b) hD (hw b)
  refine kx C.ra o hk _ [.memWrite ea (nregs * 16)] T hdl (by simp) hI.good hpc (fun b => rfl)
    (fun b => ?_) (clean_write _ _) (I.sp_le hT)
    (h T hT (fun b => ⟨(hp b).regs, fun j _ => by rw [hx b]; rfl⟩) (fun b => ?_) hw' (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, SimdMemSize.ofQ, SimdMemSize.bytes, cw b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hn, RegFile.read, RegFile.write]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hpc b, pcOf_add4]

theorem mw2 : MemWidth.ofBits 2#2 = .W32 := rfl

/-- `ld4r {vt..}, [xn]` / `ld4r {vt..}, [xn], #16` of words. -/
theorem cld4r (o : Nat) (rn vt rm : BitVec 5) (post : Bool) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read rn = ea)
    (hrd : ∀ b, ∀ i, i < 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [rn] [vt, vt + 1#5, vt + 2#5, vt + 3#5] (S b) (T b)) →
      (∀ b, (T b).regs.read rn = if post then ea + 16#64 else ea) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.simdLd4r true 2#2 (.gpr rn) post rm vt) := by decide +kernel)
    (hrm : rm = 31#5 ∨ post = false := by decide) (hk : InK o := by decide)
    (hn : rn ≠ 31#5 := by decide) (hD : Scratch [rn] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr rn) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea 16 = true := fun b => (hI b).canRead (C.env b) (hrd b)
  let T := fun b => execInstPure (.simdLd4r true 2#2 (.gpr rn) post rm vt) (S b)
  let W := fun b => ((((S b).writeVReg128 vt
      (replicateSimdElem true .W32 ((S b).mem.readSized .W32 false (ea + 0#64)))).writeVReg128 (vt + 1#5)
      (replicateSimdElem true .W32 ((S b).mem.readSized .W32 false (ea + 4#64)))).writeVReg128 (vt + 2#5)
      (replicateSimdElem true .W32 ((S b).mem.readSized .W32 false (ea + (4#64 + 4#64))))).writeVReg128
      (vt + 3#5) (replicateSimdElem true .W32 ((S b).mem.readSized .W32 false (ea + (4#64 + 4#64 + 4#64))))
  have hWk : ∀ b, ∀ j, j ∉ [vt, vt + 1#5, vt + 2#5, vt + 3#5] → (W b).vregs.read j = (S b).vregs.read j := by
    intro b j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp [W, CpuState.writeVReg128, VRegFile.read, VRegFile.write, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  have hx : ∀ b, ∃ X : VRegFile, (∀ j, j ∉ [vt, vt + 1#5, vt + 2#5, vt + 3#5] → X.read j = (S b).vregs.read j) ∧
      T b = if post then (({ S b with vregs := X }).writeReg64 (.gpr rn) (ea + 16#64)).advancePC
      else ({ S b with vregs := X }).advancePC := fun b => by
    refine ⟨(W b).vregs, hWk b, ?_⟩
    rcases hrm with hrm | hrm
    · subst hrm
      simp only [T, execInstPure, checkRegSPAligned, e b, mw2, MemWidth.bytes, show 4 * 4 = 16 from rfl, cr b,
        Bool.not_true, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
      rfl
    · subst hrm
      simp only [T, execInstPure, checkRegSPAligned, e b, mw2, MemWidth.bytes, show 4 * 4 = 16 from rfl, cr b,
        Bool.not_true, Bool.false_eq_true, if_false]
      rfl
  have hp : ∀ b, Pure [rn] [vt, vt + 1#5, vt + 2#5, vt + 3#5] (S b) (T b) := fun b => by
    obtain ⟨X, hXk, hX⟩ := hx b
    rw [hX]
    cases post
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hXk⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, hXk⟩
      have : j ≠ rn := by simpa using hj
      simp [CpuState.writeReg64, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 16] T hdl (by simp) hI.good hpc (fun b => rfl) (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkRegSPAligned, e b, mw2, MemWidth.bytes, show 4 * 4 = 16 from rfl, cr b, Bool.not_true,
      Bool.false_eq_true, if_false]
  · obtain ⟨X, -, hX⟩ := hx b
    rw [hX]
    cases post
    · simp [CpuState.advancePC, hea b]
    · simp [CpuState.advancePC, CpuState.writeReg64, hn, RegFile.read, RegFile.write]
  · obtain ⟨X, -, hX⟩ := hx b
    rw [hX]
    cases post <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `ldp xd1, xd2, [xn], #off` (`d1`, `d2`, `n` distinct): the loaded words. -/
theorem cldp_post (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n = ea)
    (hrd : ∀ b, ∀ i, i < 16 → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [n, d1, d2] [] (S b) (T b)) →
      (∀ b, (T b).regs.read n = ea + off) →
      (∀ b, (T b).regs.read d1 = (S b).mem.read64 ea) →
      (∀ b, (T b).regs.read d2 = (S b).mem.read64 (ea + 8#64)) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide)
    (hn : n ≠ 31#5 := by decide) (h1 : d1 ≠ 31#5 := by decide) (h2 : d2 ≠ 31#5 := by decide)
    (h1n : d1 ≠ n := by decide) (h2n : d2 ≠ n := by decide) (h12 : d1 ≠ d2 := by decide)
    (hD : Scratch [n, d1, d2] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr := fun b => canRead_split ((fun b => fun i hi => (hI b).readable (C.env b) (hrd b i hi)) b)
  let T := fun b => execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = ((((S b).writeReg64 (.gpr n) (ea + off)).writeReg .W64 (.gpr d1)
      ((S b).mem.readSized .X64 false ea)).writeReg .W64 (.gpr d2)
      ((S b).mem.readSized .X64 false (ea + 8#64))).advancePC := fun b => by
    simp only [T, execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, if_false]
  have hp : ∀ b, Pure [n, d1, d2] [] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, fun _ _ => rfl⟩
    simp only [List.mem_cons, not_or] at hj
    simp [CpuState.writeReg, CpuState.writeReg64, hn, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, hj.1, hj.2.1, hj.2.2.1]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 8, .memRead (ea + 8#64) 8] T hdl (by simp) hI.good hpc
    (fun b => rfl) (fun b => ?_) (clean_read2 _ _ _ _) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b, pairMemWidth,
      MemWidth.bytes, (cr b).1, (cr b).2, Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, hn, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, h1n.symm, h2n.symm]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, h12, Mem.readSized]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, h1, h2, CpuState.advancePC, RegFile.read,
      RegFile.write, Mem.readSized]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `ldr` without write-back. -/
theorem cldr (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hrd : ∀ b, ∀ i, i < sz.bytes → IsReadable (C.E b).mem (ea + BitVec.ofNat 64 i))
    (h : ∀ T, I C T → (∀ b, Pure [d] [] (S b) (T b)) →
      (∀ b, (T b).regs.read d = ldVal w ((S b).mem.readSized sz false ea)) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldr w sz false (.gpr d) addr) := by decide +kernel)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true := by intro; rfl)
    (hk : InK o := by decide) (hd : (d == 31#5) = false := by decide)
    (hD : Scratch [d] := by decide) : Reach k C.E S Q := by
  have cr : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => (hI b).canRead (C.env b) (hrd b)
  let T := fun b => ({ S b with regs := (S b).regs.write d (ldVal w ((S b).mem.readSized sz false ea)), pc := (S b).pc + 4#64 } : State)
  have hp : ∀ b, Pure [d] [] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ d := by simpa using hj
      simp [T, RegFile.read, RegFile.write, this], fun _ _ => rfl⟩
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea sz.bytes] T hdl (by simp) hI.good hpc
    (fun b => exec_ldr (S b) w sz d addr ea _ hd (hal b) (hea b) (cr b) rfl) (fun b => ?_)
    (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_))
  · exact eff_ldr _ _ w sz _ addr ea (hI b).dit (hal b) (by rw [hea b]) (cr b)
  · simp [T, RegFile.read, RegFile.write]
  · simp [T, hpc b, pcOf_add4]

/-- `ldrb wd, [xn, #off]!`. -/
theorem cldrb_pre (o : Nat) (d n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n + off = ea)
    (hrd : ∀ b, IsReadable (C.E b).mem ea)
    (h : ∀ T, I C T → (∀ b, Pure [n, d] [] (S b) (T b)) → (∀ b, (T b).regs.read n = ea) →
      (∀ b, (T b).regs.read d = ((S b).mem.read8 ea).zeroExtend 64) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide) (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (hdn : d ≠ n := by decide) (hD : Scratch [n, d] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) + off = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have cr : ∀ b, (S b).mem.canRead ea 1 = true := fun b =>
    (hI b).canRead (C.env b) (fun i hi => by
      rw [show i = 0 by omega]; simpa using hrd b)
  let T := fun b => execInstPure (.ldr .W32 .B8 false (.gpr d) (.PreIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = (((S b).writeReg64 (.gpr n) ea).writeReg .W32 (.gpr d)
      ((S b).mem.readSized .B8 false ea)).advancePC := fun b => by
    simp only [T, execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, cr b, Bool.not_true, Bool.false_eq_true, if_false]
  have hp : ∀ b, Pure [n, d] [] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, fun _ _ => rfl⟩
    simp only [List.mem_cons, not_or] at hj
    simp [CpuState.writeReg, CpuState.writeReg64, hn, hd, CpuState.advancePC, RegFile.read,
      RegFile.write, hj.1, hj.2.1]
  have hT : I C T := hI.of_pure hp hD
  refine kx C.ra o hk _ [.memRead ea 1] T hdl (by simp) hI.good hpc
    (fun b => rfl) (fun b => ?_) (clean_read _ _) (I.sp_le hT) (h T hT hp (fun b => ?_) (fun b => ?_) (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b,
      MemWidth.bytes, cr b, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, hn, hd, CpuState.advancePC, RegFile.read,
      RegFile.write, hdn.symm]
  · rw [hx b]
    simp [CpuState.writeReg, CpuState.writeReg64, hd, CpuState.advancePC, RegFile.read,
      RegFile.write, Mem.readSized]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc b, pcOf_add4]

/-- `strb wt, [xn], #1` into the output. -/
theorem cstrb_post (o : Nat) (t n : BitVec 5) (off ea : BitVec 64)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hea : ∀ b, (S b).regs.read n = ea) (hout : OutB C.P ea)
    (h : ∀ T, I C T → (∀ b, Keep [n] [] (S b) (T b)) → (∀ b, (T b).regs.read n = ea + off) →
      (∀ b, Wrote (InSeg ea 1) (S b).mem (T b).mem) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) := by
      decide +kernel)
    (hk : InK o := by decide) (hn : n ≠ 31#5 := by decide)
    (hD : Scratch [n] := by decide) : Reach k C.E S Q := by
  have e : ∀ b, (S b).readReg64 (.gpr n) = ea := fun b => by rw [rd64 _ _ hn, hea b]
  have rw1 : ∀ b, RwN (S b).mem ea 1 := fun b =>
    (hI b).rwN (C.env b) (fun i hi => (C.env b).outA _ (by rw [show i = 0 by omega]; simpa using hout))
  have cw : ∀ b, (S b).mem.canWrite ea 1 = true := fun b => canWrite_rw (rw1 b)
  let T := fun b => execInstPure (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (S b)
  have hx : ∀ b, T b = (((S b).setMem ((S b).mem.writeSized .B8 ea ((S b).readReg64 (.gpr t)))).writeReg64
      (.gpr n) (ea + off)).advancePC := fun b => by
    simp only [T, execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      evalAddrMode, e b, MemWidth.bytes, cw b, Bool.not_true, Bool.false_eq_true, if_false]
  have hp : ∀ b, PureR [n] (S b) (T b) := fun b => by
    rw [hx b]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    have : j ≠ n := by simpa using hj
    simp [CpuState.writeReg64, CpuState.setMem, hn, CpuState.advancePC, RegFile.read, RegFile.write, this]
  have hw : ∀ b, Wrote (OutB C.P) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact Wrote.w8 _ hout (by simpa using rw1 b 0 (by omega))
  have hw' : ∀ b, Wrote (InSeg ea 1) (S b).mem (T b).mem := fun b => by
    rw [hx b]
    exact Wrote.w8 _ ⟨0, by omega, by simp⟩ (by simpa using rw1 b 0 (by omega))
  have hT : I C T := fun b => (hI b).of_pureR (hp b) hD (hw b)
  refine kx C.ra o hk _ [.memWrite ea 1] T hdl (by simp) hI.good hpc (fun b => rfl)
    (fun b => ?_) (clean_write _ _) (I.sp_le hT)
    (h T hT (fun b => ⟨(hp b).regs, fun j _ => by rw [hx b]; rfl⟩) (fun b => ?_) hw' (fun b => ?_))
  · simp only [instEffects, (hI b).dit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, e b,
      MemWidth.bytes, cw b, Bool.not_true, Bool.false_eq_true, if_false]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hn, RegFile.read, RegFile.write]
  · rw [hx b]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem, hpc b, pcOf_add4]

end

end Q794O
end

section
/-!
# q794 open kernel: the prologue (`0x1007bc0`-`0x1007bd4`)

`stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; ...; stp d14, d15, [sp, #64]`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem apartF (F : BitVec 64) (o o' : Nat) (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o + 8 < 2 ^ 32) (ho' : o' + 8 < 2 ^ 32) :
    Apart (F + BitVec.ofNat 64 o) 8 (F + BitVec.ofNat 64 o') 8 := by
  intro i hi
  unfold Off
  have e : F + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (F + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The frame contents after the prologue: `vals j` at `F + 8 j`, for `j < c`. -/
def FrameAt (m : Memory) (F : BitVec 64) (vals : Nat → BitVec 64) (c : Nat) : Prop :=
  ∀ j, j < c → m.read64 (F + BitVec.ofNat 64 (8 * j)) = vals j

theorem frameAt_push {m : Memory} {F : BitVec 64} {vals : Nat → BitVec 64} {c : Nat}
    (h : FrameAt m F vals c) (hc : c < 10) (v : BitVec 64) (hv : vals c = v) :
    FrameAt (m.write64 (F + BitVec.ofNat 64 (8 * c)) v) F vals (c + 1) := by
  intro j hj
  by_cases e : j = c
  · subst e; rw [read64_write64_same, hv]
  · rw [read64_write64_apart _ _ _ _ (apartF F (8 * j) (8 * c) (by omega) (by omega) (by omega))]
    exact h j (by omega)

theorem wrote_push {m0 m : Memory} {F : BitVec 64} (w : Wrote (InRange F 80) m0 m)
    (hrw : ∀ i, i < 80 → IsRw m0 (F + BitVec.ofNat 64 i)) (hF : F.toNat + 80 < 2 ^ 64)
    (c : Nat) (hc : c < 10) (v : BitVec 64) :
    Wrote (InRange F 80) m0 (m.write64 (F + BitVec.ofNat 64 (8 * c)) v) := by
  refine w.trans (Wrote.w64 v (fun i hi => ?_) (fun i hi => w.isRw ?_))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add F 80 _ (by omega) (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrw _ (by omega)

def stpDMem (s : State) (ea : BitVec 64) (vt1 vt2 : BitVec 5) : Memory :=
  (s.mem.write64 ea ((s.vregs.read vt1).truncate 64)).write64 (ea + 8#64) ((s.vregs.read vt2).truncate 64)

/-- `stp dt1, dt2, [sp, #off]`. -/
theorem exec_stpD (s : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stpSimd .D64 vt1 vt2 (.Offset .sp off)) s =
      { s with mem := stpDMem s ea vt1 vt2, pc := s.pc + 4#64 } := by
  simp only [execInstPure, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, SimdMemSize.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  rfl

theorem eff_stpD (s s' : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stpSimd .D64 vt1 vt2 (.Offset .sp off)) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode, CpuState.readReg64,
    hea, SimdMemSize.bytes, canWrite_rw hw1, canWrite_rw hw2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, if_false]

/-- The values the prologue saves: `x29`, `x30`, then the low halves of `v8`-`v15`. -/
def frameVals (E : State) (j : Nat) : BitVec 64 :=
  if j = 0 then E.regs.read 29 else if j = 1 then E.regs.read 30
  else (E.vregs.read (BitVec.ofNat 5 (j + 6))).truncate 64

/-- During the prologue: `c` words of the frame saved. -/
structure PS (c : Nat) (E S : State) : Prop where
  sp : S.sp = E.sp - 80#64
  regs : ∀ i : BitVec 5, i ≠ 29#5 → S.regs.read i = E.regs.read i
  vregs : S.vregs = E.vregs
  status : S.status = E.status
  dit : S.dit = E.dit
  tp : S.tpidrEl0 = E.tpidrEl0
  fpsr : S.fpsr = E.fpsr
  excl : S.exclFails = E.exclFails
  os : S.os = E.os
  w : Wrote (InRange (E.sp - 80#64) 80) E.mem S.mem
  fr : FrameAt S.mem (E.sp - 80#64) (frameVals E) c

/-- What the prologue leaves. -/
abbrev ProOut (E S : State) : Prop := PS 10 E S

theorem fadd (F : BitVec 64) (c : Nat) : F + BitVec.ofNat 64 (8 * c) + 8#64 = F + BitVec.ofNat 64 (8 * (c + 1)) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * c) + 8#64 = BitVec.ofNat 64 (8 * (c + 1)) by
    rw [show 8 * (c + 1) = 8 * c + 8 by omega, BitVec.ofNat_add]]

/-- `s` with memory `m` and program counter `p`. -/
def withMP (s : State) (m : Memory) (p : BitVec 64) : State := { s with mem := m, pc := p }

section
variable {k : State → State} {Q : (Bool → State) → Prop}

/-- One `stp dN, dN+1, [sp, #8c]` of the prologue, as a frame push. -/
theorem pro_stpD {E S : Bool → State} (hR : RA E) (o c : Nat) (vt : BitVec 5) (F : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * c)))))
    (hk : InK o) (hc : c + 1 < 10)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o) (hsp : ∀ b, (S b).sp = F) (hal : F.toNat % 16 = 0)
    (hspE : ∀ b, F.toNat ≤ (E b).sp.toNat)
    (hF : F.toNat + 80 < 2 ^ 64) (hc2 : 2 ≤ c)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (S b).mem (F + BitVec.ofNat 64 i))
    (h : Reach k E (fun b => withMP (S b) (stpDMem (S b) (F + BitVec.ofNat 64 (8 * c)) vt (vt + 1#5))
      (pcOf (o + 4))) Q) : Reach k E S Q := by
  have hea : ∀ b, (S b).sp + BitVec.ofNat 64 (8 * c) = F + BitVec.ofNat 64 (8 * c) := fun b => by
    rw [hsp b]
  have hal' : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [hsp b]; simpa using (Poly.align_iff F).mpr hal
  have w1 : ∀ b, RwN (S b).mem (F + BitVec.ofNat 64 (8 * c)) 8 := fun b i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrw b _ (by omega)
  have w2 : ∀ b, RwN (S b).mem (F + BitVec.ofNat 64 (8 * c) + 8#64) 8 := fun b i hi => by
    rw [fadd, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrw b _ (by omega)
  refine kx hR o hk _ _ _ hdec (by simp) hg hpc
    (fun b => (exec_stpD (S b) vt (vt + 1#5) _ _ (hal' b) (hea b) (w1 b) (w2 b)).trans (by rw [hpc b, pcOf_add4]; rfl))
    (fun b => eff_stpD _ _ vt (vt + 1#5) _ _ (hg b).2.2 (hal' b) (hea b) (w1 b) (w2 b))
    (clean_write2 _ _ _ _) (fun b _ => by simp only [withMP]; rw [hsp b]; exact hspE b) h

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : Code m' := by
  intro i hi
  obtain ⟨hp, hr⟩ := hc i hi
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ (fun ha => ?_), hr]
  have := (hA _ ha).1
  rw [hp] at this
  cases this

def withRP (s : State) (r : RegFile) (p : BitVec 64) : State := { s with regs := r, pc := p }

theorem frameAt_zero (m : Memory) (F : BitVec 64) (v : Nat → BitVec 64) : FrameAt m F v 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem exec_movsp (s : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) s =
      withRP s (s.regs.write 29#5 s.sp) (s.pc + 4#64) := by
  have r : s.readReg .W64 .sp = s.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, Poly.addc64]
  simp [CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, withRP]

theorem PS.good {c : Nat} {E S : State} (h : PS c E S) (hc : Code E.mem)
    (hst : E.status = .Running) (hd : E.dit = true)
    (hrw : ∀ i, i < 80 → IsRw E.mem (E.sp - 80#64 + BitVec.ofNat 64 i)) (hF : (E.sp - 80#64).toNat + 80 < 2 ^ 64) :
    Code S.mem ∧ S.status = .Running ∧ S.dit = true :=
  ⟨code_wrote hc h.w (fun a ha => by
      have : a = E.sp - 80#64 + BitVec.ofNat 64 (a.toNat - (E.sp - 80#64).toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_of _ _ (by unfold InRange at ha; omega)]
        unfold InRange at ha; omega
      rw [this]; exact hrw _ (by unfold InRange at ha; omega)),
    h.status.trans hst, h.dit.trans hd⟩

/-- `mov x29, sp`. -/
theorem pro_mov {E S : Bool → State} (hR : RA E) (hg : Good S)
    (hpc : ∀ b, (S b).pc = pcOf 0x6bc4) (hS : ∀ b, PS 2 (E b) (S b))
    (h : ∀ T, (∀ b, (T b).pc = pcOf 0x6bc8) → (∀ b, PS 2 (E b) (T b)) → Reach k E T Q) :
    Reach k E S Q := by
  refine kxp hR 0x6bc4 (by decide) (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) (fun b => withRP (S b) ((S b).regs.write 29#5 (S b).sp) (pcOf 0x6bc8))
    (by decide +kernel) hg hpc (fun b => by rw [exec_movsp, hpc b, pcOf_add4]) (fun b h => h)
    (h _ (fun b => rfl) (fun b => ?_)) (by simp) rfl (fun _ _ => rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hS b
  refine ⟨a1, fun i hi => ?_, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  simp only [withRP, RegFile.read, RegFile.write, hi, if_false]
  exact a2 i hi

/-- `stp dN, dN+1, [sp, #8c]`. -/
theorem pro_stp {E S : Bool → State} (hR : RA E) (o c : Nat) (vt : BitVec 5) (hc : c + 1 < 10) (hc2 : 2 ≤ c)
    (hdec : decode (word o) = some (.stpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * c)))))
    (hk : InK o) (hv1 : BitVec.ofNat 5 (c + 6) = vt) (hv2 : BitVec.ofNat 5 (c + 1 + 6) = vt + 1#5)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o) (hS : ∀ b, PS c (E b) (S b))
    (sp0 : BitVec 64) (hsp : ∀ b, (E b).sp = sp0) (hal : (sp0 - 80#64).toNat % 16 = 0)
    (hlo : 80 ≤ sp0.toNat)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i))
    (h : ∀ T, (∀ b, (T b).pc = pcOf (o + 4)) → (∀ b, PS (c + 2) (E b) (T b)) → Reach k E T Q) :
    Reach k E S Q := by
  have hsp0 := sp0.isLt
  have hFn : (sp0 - 80#64).toNat = sp0.toNat - 80 := by rw [BitVec.toNat_sub]; simp; omega
  have hEF : ∀ b, (E b).sp - 80#64 = sp0 - 80#64 := fun b => by rw [hsp b]
  refine pro_stpD hR o c vt (sp0 - 80#64) hdec hk hc hg hpc (fun b => by rw [(hS b).sp, hEF b]) hal
    (fun b => by rw [hsp b, hFn]; omega) (by omega) hc2
    (fun b i hi => (hS b).w.isRw (hrw b i hi)) (h _ (fun b => rfl) (fun b => ?_))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hS b
  rw [hEF b] at a10 a11
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_, ?_⟩
  · show Wrote _ _ (stpDMem (S b) _ vt (vt + 1#5))
    rw [hEF b]
    unfold stpDMem
    rw [fadd]
    exact wrote_push (wrote_push a10 (hrw b) (by omega) c (by omega) _) (hrw b) (by omega) (c + 1) hc _
  · show FrameAt (stpDMem (S b) _ vt (vt + 1#5)) _ _ _
    rw [hEF b]
    unfold stpDMem
    rw [fadd]
    refine frameAt_push (frameAt_push a11 (by omega) _ ?_) hc _ ?_
    · rw [a3]; unfold frameVals; rw [if_neg (by omega), if_neg (by omega), hv1]
    · rw [a3]; unfold frameVals; rw [if_neg (by omega), if_neg (by omega), hv2]

/-- The prologue. -/
theorem pro {E : Bool → State} (hR : RA E) (sp0 : BitVec 64)
    (hpc : ∀ b, (E b).pc = pcOf 0x6bc0) (hg : Good E) (hsp : ∀ b, (E b).sp = sp0)
    (hal : sp0.toNat % 16 = 0) (hlo : 80 ≤ sp0.toNat)
    (hrw : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i))
    (h : ∀ S, (∀ b, (S b).pc = pcOf 0x6bd8) → (∀ b, ProOut (E b) (S b)) → Reach k E S Q) :
    Reach k E E Q := by
  obtain ⟨F, hFd⟩ : ∃ F, F = sp0 - 80#64 := ⟨_, rfl⟩
  have hFn : F.toNat = sp0.toNat - 80 := by rw [hFd, BitVec.toNat_sub]; simp; omega
  have eF : sp0 + 0xffffffffffffffb0#64 = F + BitVec.ofNat 64 (8 * 0) := by rw [hFd]; bv_omega
  have eF1 : sp0 + 0xffffffffffffffb0#64 + 8#64 = F + BitVec.ofNat 64 (8 * 1) := by rw [eF, fadd]
  have hEF : ∀ b, (E b).sp - 80#64 = F := fun b => by rw [hsp b, hFd]
  rw [← hFd] at hrw
  have hsp0 := sp0.isLt
  have hal' : ∀ b, (E b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [hsp b]; simpa using (Poly.align_iff sp0).mpr hal
  have rwF : ∀ (m : Memory) (c : Nat), c < 10 → (∀ i, i < 80 → IsRw m (F + BitVec.ofNat 64 i)) →
      RwN m (F + BitVec.ofNat 64 (8 * c)) 8 := fun m c hc hm i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  have hFlt : F.toNat + 80 < 2 ^ 64 := by omega
  -- the frame stays read-write and the code in place
  have keep : ∀ b (m : Memory), Wrote (InRange F 80) (E b).mem m →
      (∀ i, i < 80 → IsRw m (F + BitVec.ofNat 64 i)) ∧ Code m := fun b m w =>
    ⟨fun i hi => w.isRw (hrw b i hi), code_wrote (hg b).1 w (fun a ha => by
      have : a = F + BitVec.ofNat 64 (a.toNat - F.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_of _ _ (by unfold InRange at ha; omega)]
        unfold InRange at ha; omega
      rw [this]; exact hrw b _ (by unfold InRange at ha; omega))⟩
  refine stepStpPre (pcOf 0x6bc0) 0x6bc0 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffb0#64 sp0
    (fun b => (E b).regs.read 29) (fun b => (E b).regs.read 30) (by decide +kernel) rfl (by decide)
    (by decide) hg hpc (inK_ra hR (by decide)) hsp hal' (fun b => by rw [eF]; exact rwF _ 0 (by omega) (hrw b))
    (fun b => by rw [eF1]; exact rwF _ 1 (by omega) (hrw b)) (fun b => rd64 _ _ (by decide))
    (fun b => rd64 _ _ (by decide)) ?_ (fun b _ => by rw [eF]; simp [hsp b, hFn])
  rw [eF, fadd]
  have hal80 : (sp0 - 80#64).toNat % 16 = 0 := by rw [← hFd, hFn]; omega
  have hrw' : ∀ b, ∀ i, i < 80 → IsRw (E b).mem (sp0 - 80#64 + BitVec.ofNat 64 i) := by
    rw [← hFd]; exact hrw
  have hps : ∀ {c : Nat} {T : Bool → State}, (∀ b, PS c (E b) (T b)) → Good T := fun hT b =>
    (hT b).good (hg b).1 (hg b).2.1 (hg b).2.2 (by rw [hsp b]; exact hrw' b) (by rw [hsp b, ← hFd]; omega)
  have p2 : ∀ b, PS 2 (E b) ({ E b with
      regs := (E b).regs, sp := F + BitVec.ofNat 64 (8 * 0), pc := pcOf 0x6bc0 + 4#64,
      mem := ((E b).mem.write64 (F + BitVec.ofNat 64 (8 * 0)) ((E b).regs.read 29)).write64
        (F + BitVec.ofNat 64 (8 * 1)) ((E b).regs.read 30) }) := fun b => by
    refine ⟨by show F + BitVec.ofNat 64 (8 * 0) = _; rw [hsp b, ← hFd]; simp, fun i _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hEF b]
      exact wrote_push (wrote_push (Wrote.refl _ (E b).mem) (hrw b) hFlt 0 (by omega) ((E b).regs.read 29))
        (hrw b) hFlt 1 (by omega) ((E b).regs.read 30)
    · rw [hEF b]
      have f0 := frameAt_push (frameAt_zero (E b).mem F (frameVals (E b))) (c := 0) (by omega)
        ((E b).regs.read 29) (by simp [frameVals])
      exact frameAt_push f0 (by omega) ((E b).regs.read 30) (by simp [frameVals])
  refine pro_mov hR (hps p2) (fun b => by simp [pcOf_add4]) p2 (fun T1 hpc1 h1 => ?_)
  refine pro_stp hR 0x6bc8 2 8#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h1) hpc1 h1
    sp0 hsp hal80 hlo hrw' (fun T2 hpc2 h2 => ?_)
  refine pro_stp hR 0x6bcc 4 10#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h2) hpc2 h2
    sp0 hsp hal80 hlo hrw' (fun T3 hpc3 h3 => ?_)
  refine pro_stp hR 0x6bd0 6 12#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h3) hpc3 h3
    sp0 hsp hal80 hlo hrw' (fun T4 hpc4 h4 => ?_)
  refine pro_stp hR 0x6bd4 8 14#5 (by omega) (by omega) (by decide +kernel) (by decide) rfl rfl (hps h4) hpc4 h4
    sp0 hsp hal80 hlo hrw' (fun T5 hpc5 h5 => h T5 hpc5 h5)

end

end Q794O
end

section
/-!
# q794 open kernel: the epilogue (`0x1007974`-`0x1007988`)

`ldp d8, d9, [sp, #16]; ...; ldp d14, d15, [sp, #64]; ldp x29, x30, [sp], #80; ret`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- The return state, as `Q772.Poly.Ret` but with only the low halves of `v8`-`v15`. -/
structure RetL (A : BitVec 64 → Prop) (E T : State) : Prop where
  pc : T.pc = E.regs.read 30
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vlo : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (T.vregs.read i).extractLsb' 0 64 = (E.vregs.read i).extractLsb' 0 64
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os
  mem : Wrote A E.mem T.mem

/-- Bytes written after the prologue: the output and the tag. -/
def OutT (P : Pub) (a : BitVec 64) : Prop := OutB P a ∨ InBuf (P.data, 16) a

/-- The epilogue's states: `c` of `d8`-`d15` restored. -/
structure EpiS (P : Pub) (E : State) (M1 Mf : Memory) (c : Nat) (s : State) : Prop where
  status : s.status = .Running
  dit : s.dit = true
  tp : s.tpidrEl0 = E.tpidrEl0
  fpsr : s.fpsr = E.fpsr
  excl : s.exclFails = E.exclFails
  os : s.os = E.os
  sp : s.sp = P.sp0 - 80#64
  w : Wrote (OutT P) M1 s.mem
  hi : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≠ 29 → i.toNat ≠ 30 → s.regs.read i = E.regs.read i
  vlo : ∀ j, j < c → (s.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64 =
    (E.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64
  mf : s.mem = Mf

def ldpDV (s : State) (ea : BitVec 64) (vt1 vt2 : BitVec 5) : VRegFile :=
  (s.vregs.write vt1 ((s.mem.read64 ea).zeroExtend 128)).write vt2 ((s.mem.read64 (ea + 8#64)).zeroExtend 128)

def withVP (s : State) (v : VRegFile) (p : BitVec 64) : State := { s with vregs := v, pc := p }

theorem exec_ldpD (s : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hr1 : s.mem.canRead ea 8 = true) (hr2 : s.mem.canRead (ea + 8#64) 8 = true) :
    execInstPure (.ldpSimd .D64 vt1 vt2 (.Offset .sp off)) s = withVP s (ldpDV s ea vt1 vt2) (s.pc + 4#64) := by
  simp only [execInstPure, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, SimdMemSize.bytes, hr1, hr2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  rfl

theorem eff_ldpD (s s' : State) (vt1 vt2 : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true)
    (hea : s.sp + off = ea) (hr1 : s.mem.canRead ea 8 = true) (hr2 : s.mem.canRead (ea + 8#64) 8 = true) :
    instEffects s s' (.ldpSimd .D64 vt1 vt2 (.Offset .sp off)) = [.memRead ea 8, .memRead (ea + 8#64) 8] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode, CpuState.readReg64,
    hea, SimdMemSize.bytes, hr1, hr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]

theorem lo_trunc (x : BitVec 128) : ((x.truncate 64).zeroExtend 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 128 by omega]

section
variable {P : Pub} {A : BitVec 64 → Prop} {E : State} {M1 m : Memory}

theorem frame_byte (hE : Env P A E M1) (j i : Nat) (hj : j < 10) (hi : i < 8) :
    Frame P (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
  have := sp80 hE.spLo
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Frame
  exact inRange_add _ 80 _ (by have := hE.spHi; omega) (by omega)

theorem frame_rd (hE : Env P A E M1) (hw : Wrote (OutT P) M1 m) (j : Nat) (hj : j < 10) :
    m.read64 (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) = M1.read64 (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) ∧
    RwN m (P.sp0 - 80#64 + BitVec.ofNat 64 (8 * j)) 8 := by
  refine ⟨read64_congr (P := fun a => Frame P a) (fun a ha => hw.rd a ?_) _ (fun i hi => frame_byte hE j i hj hi),
    fun i hi => ?_⟩
  · rintro (h | h)
    · exact hE.outNotFrame a h ha
    · exact hE.dataNotFrame a ⟨h.1, by have := h.2; simp at this ⊢; omega⟩ ha
  · have fb := frame_byte hE j i hj hi
    exact hw.isRw (hE.w1.isRw (hE.aRw _ (hE.frameA _ fb)))

end

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx} {Mf : Bool → Memory}

/-- `ldp dN, dN+1, [sp, #16 + 8c]`. -/
theorem epi_ldp (o c : Nat) (vt : BitVec 5) (hc : c + 3 < 10)
    (hdec : decode (word o) = some (.ldpSimd .D64 vt (vt + 1#5) (.Offset .sp (BitVec.ofNat 64 (8 * (c + 2))))))
    (hk : InK o) (hv1 : BitVec.ofNat 5 (8 + c) = vt) (hv2 : BitVec.ofNat 5 (8 + (c + 1)) = vt + 1#5)
    (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf o)
    (hS : ∀ b, EpiS C.P (C.E b) (C.M1 b) (Mf b) c (S b))
    (h : ∀ T, Good T → (∀ b, (T b).pc = pcOf (o + 4)) → (∀ b, EpiS C.P (C.E b) (C.M1 b) (Mf b) (c + 2) (T b)) →
      Reach k C.E T Q) : Reach k C.E S Q := by
  have hE := C.env
  have hal : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [(hS b).sp]
    have := sp80 (hE b).spLo
    simpa using (Poly.align_iff _).mpr (by rw [this]; have := (hE b).spAl; omega)
  have hea : ∀ b, (S b).sp + BitVec.ofNat 64 (8 * (c + 2)) = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) :=
    fun b => by rw [(hS b).sp]
  have f1 := fun b => frame_rd (hE b) (hS b).w (c + 2) (by omega)
  have f2 := fun b => frame_rd (hE b) (hS b).w (c + 3) (by omega)
  have e2 : C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) + 8#64 = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 3)) :=
    fadd _ _
  have r1 : ∀ b, (S b).mem.canRead (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2))) 8 = true :=
    fun b => canRead_rw (f1 b).2
  have r2 : ∀ b, (S b).mem.canRead (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2)) + 8#64) 8 = true :=
    fun b => by rw [e2]; exact canRead_rw (f2 b).2
  let T := fun b => withVP (S b) (ldpDV (S b) (C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * (c + 2))) vt (vt + 1#5))
    (pcOf (o + 4))
  have hT : ∀ b, EpiS C.P (C.E b) (C.M1 b) (Mf b) (c + 2) (T b) := fun b => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hS b
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun j hj => ?_, a11⟩
    simp only [T, withVP, ldpDV, VRegFile.read, VRegFile.write]
    by_cases j1 : j = c + 1
    · subst j1
      rw [if_pos hv2, e2, (f2 b).1, hfr b _ (by omega)]
      unfold frameVals
      rw [if_neg (by omega), if_neg (by omega), show c + 1 + 2 + 6 = 8 + (c + 1) by omega]
      exact lo_trunc _
    by_cases j0 : j = c
    · subst j0
      have : BitVec.ofNat 5 (8 + j) ≠ vt + 1#5 := by
        rw [← hv2]; intro e
        have := congrArg BitVec.toNat e; simp at this; omega
      rw [if_neg this, if_pos hv1, (f1 b).1, hfr b _ (by omega)]
      unfold frameVals
      rw [if_neg (by omega), if_neg (by omega), show j + 2 + 6 = 8 + j by omega]
      exact lo_trunc _
    have n1 : BitVec.ofNat 5 (8 + j) ≠ vt + 1#5 := by
      rw [← hv2]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have n0 : BitVec.ofNat 5 (8 + j) ≠ vt := by
      rw [← hv1]; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [if_neg n1, if_neg n0]
    exact a10 j (by omega)
  have hgT : Good T := fun b => ⟨(hg b).1, (hT b).status, (hT b).dit⟩
  refine kx C.ra o hk _ _ T hdec (by simp) hg hpc
    (fun b => (exec_ldpD (S b) vt (vt + 1#5) _ _ (hal b) (hea b) (r1 b) (r2 b)).trans (by rw [hpc b, pcOf_add4]))
    (fun b => eff_ldpD _ _ vt (vt + 1#5) _ _ (hS b).dit (hal b) (hea b) (r1 b) (r2 b))
    (clean_read2 _ _ _ _) (fun b hb => by simpa [T, withVP] using hb) (h T hgT (fun b => rfl) hT)

/-- `ldp x29, x30, [sp], #80; ret`: the return. -/
theorem epi_end (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = pcOf 0x7af4)
    (hS : ∀ b, EpiS C.P (C.E b) (C.M1 b) (Mf b) 8 (S b)) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b) ∧ (T b).mem = Mf b) := by
  have hE := C.env
  have hal : ∀ b, (S b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [(hS b).sp]
    have := sp80 (hE b).spLo
    simpa using (Poly.align_iff _).mpr (by rw [this]; have := (hE b).spAl; omega)
  have f0 := fun b => frame_rd (hE b) (hS b).w 0 (by omega)
  have f1 := fun b => frame_rd (hE b) (hS b).w 1 (by omega)
  have e0 : C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * 0) = C.P.sp0 - 80#64 := by simp
  have e1 : C.P.sp0 - 80#64 + 8#64 = C.P.sp0 - 80#64 + BitVec.ofNat 64 (8 * 1) := rfl
  rw [e0] at f0
  have v1 : ∀ b, (S b).mem.read64 (C.P.sp0 - 80#64) = (C.E b).regs.read 29 := fun b => by
    rw [(f0 b).1, ← e0, hfr b 0 (by omega)]; rfl
  have v2 : ∀ b, (S b).mem.read64 (C.P.sp0 - 80#64 + 8#64) = (C.E b).regs.read 30 := fun b => by
    rw [e1, (f1 b).1, hfr b 1 (by omega)]; rfl
  have hsp80 : C.P.sp0 - 80#64 + 0x50#64 = C.P.sp0 := by bv_omega
  refine stepLdpPost (pcOf 0x7af4) 0x7af4 29#5 30#5 0x50#64 (C.P.sp0 - 80#64)
    (fun b => (C.E b).regs.read 29) (fun b => (C.E b).regs.read 30) (by decide +kernel) rfl (by decide)
    (by decide) (by decide) (by decide) hg hpc (inK_ra C.ra (by decide)) (fun b => (hS b).sp) hal
    (fun b => (f0 b).2) (fun b => by rw [e1]; exact (f1 b).2) v1 v2 ?_
    (fun b _ => by rw [hsp80, (hE b).spE])
  refine kxp C.ra 0x7af8 (by decide) (.ret (.gpr 30#5))
    (fun b => ({ S b with regs := (((S b).regs.write 29#5 ((C.E b).regs.read 29)).write 30#5
      ((C.E b).regs.read 30)), sp := C.P.sp0 - 80#64 + 0x50#64, pc := (C.E b).regs.read 30 } : State))
    (by decide +kernel) (fun b => ⟨(hg b).1, (hS b).status, (hS b).dit⟩) (fun b => rfl)
    (fun b => by simp [execInstPure, CpuState.readReg64, CpuState.setPC, RegFile.read, RegFile.write])
    (fun b _ => by simp only []; rw [hsp80, (hE b).spE]) ?_ (by simp) rfl (fun _ _ => rfl)
  refine Reach.done (fun b => Or.inl ⟨(hS b).status, rfl, by simp only []; rw [hsp80, (hE b).spE]⟩)
    (fun b => ⟨?_, (hS b).mf⟩)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := hS b
  refine ⟨rfl, fun i hi => ?_, by simp only []; rw [hsp80, (hE b).spE], fun i h1 h2 => ?_,
    a1.trans (hE b).status.symm, a3, a4, a2.trans (hE b).dit.symm, a5, a6, ?_⟩
  · simp only [RegFile.read, RegFile.write]
    by_cases e30 : i = 30#5
    · rw [if_pos e30, e30]; rfl
    by_cases e29 : i = 29#5
    · rw [if_neg e30, if_pos e29, e29]; rfl
    rw [if_neg e30, if_neg e29]
    exact a9 i (by omega) (fun h => e29 (BitVec.eq_of_toNat_eq (by simp [h])))
      (fun h => e30 (BitVec.eq_of_toNat_eq (by simp [h])))
  · have := a10 (i.toNat - 8) (by omega)
    rw [show BitVec.ofNat 5 (8 + (i.toNat - 8)) = i from BitVec.eq_of_toNat_eq (by simp; omega)] at this
    exact this
  · exact ((hE b).w1.mono (hE b).frameA).trans (a8.mono fun x hx => by
      rcases hx with h | h
      · exact (hE b).outA x h
      · exact (hE b).dataA x ⟨h.1, by have := h.2; simp at this ⊢; omega⟩)

def stpMem (s : State) (a : BitVec 64) : Memory :=
  (s.mem.write64 a (s.readReg64 (.gpr 8#5))).write64 (a + 8#64) (s.readReg64 (.gpr 9#5))

/-- From the tag store (`0x1007ae0`) to the return. -/
theorem fin (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {T1 : Bool → State} (hI1 : I C T1) (hpc1 : ∀ b, (T1 b).pc = pcOf 0x7ae0)
    (e5 : ∀ b, (T1 b).regs.read 5#5 = C.P.data) :
    Reach k C.E T1 (fun T => ∀ b, RetL C.A (C.E b) (T b) ∧ (T b).mem = stpMem (T1 b) C.P.data) := by
  have hE := C.env
  have d16 : ∀ i, i < 16 → InBuf (C.P.data, 16) (C.P.data + BitVec.ofNat 64 i) := fun i hi => by
    unfold InBuf InRange; simp only; rw [toNat_add_of _ _ (by have := (hE false).bData; omega)]; omega
  have dA : ∀ i, i < 16 → InBuf (C.P.data, 48) (C.P.data + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(d16 i hi).1, by have := (d16 i hi).2; simp only at this ⊢; omega⟩
  have d8 : ∀ i, C.P.data + 8#64 + BitVec.ofNat 64 i = C.P.data + BitVec.ofNat 64 (8 + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w1 : ∀ b, RwN (T1 b).mem C.P.data 8 := fun b =>
    (hI1 b).rwN (hE b) (fun i hi => (hE b).dataA _ (dA i (by omega)))
  have w2 : ∀ b, RwN (T1 b).mem (C.P.data + 8#64) 8 := fun b =>
    (hI1 b).rwN (hE b) (fun i hi => by rw [d8]; exact (hE b).dataA _ (dA _ (by omega)))
  refine stepStp (pcOf 0x7ae0) 0x7ae0 (.gpr 8#5) (.gpr 9#5) (.Offset (.gpr 5#5) 0#64) C.P.data
    (fun b => (T1 b).readReg64 (.gpr 8#5)) (fun b => (T1 b).readReg64 (.gpr 9#5)) (by decide +kernel) rfl
    (by decide) (by decide) hI1.good hpc1 (inK_ra C.ra (by decide)) (fun b => rfl)
    (fun b => by simp [evalAddrMode, CpuState.readReg64, e5 b]) w1 w2 (fun b => rfl) (fun b => rfl) ?_
  have hU : ∀ b, EpiS C.P (C.E b) (C.M1 b) (stpMem (T1 b) C.P.data) 0 ({ T1 b with
      mem := ((T1 b).mem.write64 C.P.data ((T1 b).readReg64 (.gpr 8#5))).write64 (C.P.data + 8#64)
        ((T1 b).readReg64 (.gpr 9#5)), pc := pcOf 0x7ae0 + 4#64 }) := fun b => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI1 b
    refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_, a9, fun j hj => absurd hj (by omega), rfl⟩
    refine (a8.mono fun x hx => Or.inl hx).trans ((Wrote.w64 _ (fun i hi => Or.inr ?_) (w1 b)).trans
      (Wrote.w64 _ (fun i hi => Or.inr ?_) (fun i hi => (Wrote.w64 (A := OutT C.P) _ (fun i hi => Or.inr ?_) (w1 b)).isRw (w2 b i hi))))
    · exact d16 i (by omega)
    · rw [d8]; exact d16 _ (by omega)
    · exact d16 i (by omega)
  have hg0 : ∀ {c : Nat} {U : Bool → State} {M' : Bool → Memory}, (∀ b, EpiS C.P (C.E b) (C.M1 b) (M' b) c (U b)) → Good U :=
    fun hU b => ⟨code_wrote (hE b).code (((hE b).w1.mono (hE b).frameA).trans ((hU b).w.mono fun x hx => by
      rcases hx with h | h
      · exact (hE b).outA x h
      · exact (hE b).dataA x ⟨h.1, by have := h.2; simp at this ⊢; omega⟩)) (hE b).aRw, (hU b).status, (hU b).dit⟩
  refine epi_ldp 0x7ae4 0 8#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr (hg0 hU)
    (fun b => by simp [pcOf_add4]) hU (fun T2 hg2 hpc2 h2 => ?_)
  refine epi_ldp 0x7ae8 2 10#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg2 hpc2 h2
    (fun T3 hg3 hpc3 h3 => ?_)
  refine epi_ldp 0x7aec 4 12#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg3 hpc3 h3
    (fun T4 hg4 hpc4 h4 => ?_)
  refine epi_ldp 0x7af0 6 14#5 (by omega) (by decide +kernel) (by decide) rfl rfl hfr hg4 hpc4 h4
    (fun T5 hg5 hpc5 h5 => ?_)
  exact epi_end hfr hg5 hpc5 h5

end

end Q794O
end

section
/-!
# ChaCha20_ctr32_nohw: the scalar double round (0x1009064 .. 0x10091e0) is `innerBlock`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

end Q772
end

section
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

/-! ## Memory instructions -/

/-! ## Other register and control instructions -/

end Q783.ChN
end

section
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-- Lane `j` (bits `32 j .. 32 j + 31`). -/
def ln (x : BitVec 128) (j : Nat) : BitVec 32 := x.extractLsb' (32 * j) 32

/-- The vector with lanes `a, b, c, d` (lane 0 lowest). -/
def P4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

def ze (a : BitVec 32) : BitVec 128 := a.zeroExtend 128

theorem toNat_P4 (a b c d : BitVec 32) :
    (P4 a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [P4, toNat_append']; omega

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[simp] theorem ln_P4_0 (a b c d : BitVec 32) : ln (P4 a b c d) 0 = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_1 (a b c d : BitVec 32) : ln (P4 a b c d) 1 = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_2 (a b c d : BitVec 32) : ln (P4 a b c d) 2 = c := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_3 (a b c d : BitVec 32) : ln (P4 a b c d) 3 = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega

theorem P4_eta (x : BitVec 128) : P4 (ln x 0) (ln x 1) (ln x 2) (ln x 3) = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_P4, toNat_ln, toNat_ln, toNat_ln, toNat_ln]
  have := x.isLt
  norm_num; omega

theorem P4_ext {x y : BitVec 128} (h0 : ln x 0 = ln y 0) (h1 : ln x 1 = ln y 1) (h2 : ln x 2 = ln y 2)
    (h3 : ln x 3 = ln y 3) : x = y := by
  rw [← P4_eta x, ← P4_eta y, h0, h1, h2, h3]

/-! ## Lane extraction from the semantics' masks and shifts -/

theorem M32 : (4294967295#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) := rfl

theorem lnM (x : BitVec 128) (a : Nat) : x >>> (a * 32) &&& 4294967295#128 = ze (ln x a) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, ze, BitVec.toNat_setWidth, toNat_ln,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm a 32]
  have : x.toNat / 2 ^ (32 * a) % 2 ^ 32 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt this]

theorem toNat_ze (a : BitVec 32) : (ze a).toNat = a.toNat := by
  simp only [ze, BitVec.toNat_setWidth]; have := a.isLt; omega

theorem ze_add (a b : BitVec 32) : ze a + ze b &&& 4294967295#128 = ze (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add, toNat_ze, toNat_ze, toNat_ze,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128), Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt; have := b.isLt
  omega

theorem mbit (i : Nat) (hi : i < 128) : (4294967295#128).getLsbD i = decide (i < 32) := by
  rw [show (4294967295#128 : BitVec 128) = (BitVec.allOnes 32).zeroExtend 128 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 32 <;> simp [h, hi]

theorem ze_shr (a : BitVec 32) (k : Nat) : ze a >>> k &&& 4294967295#128 = ze (a >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
    intro h2; by_contra h3; rw [BitVec.getLsbD_of_ge a _ (by omega)] at h2; exact absurd h2 (by simp)
  · simp [h]
    intro _; exact BitVec.getLsbD_of_ge a _ (by omega)

theorem comb (a b c d : BitVec 32) :
    ze a ||| ze b <<< 32 ||| ze c <<< 64 ||| ze d <<< 96 = P4 a b c d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ze, P4, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · simp [hi, h, show i < 64 by omega, show i < 96 by omega]
  · simp [hi, show ¬ i < 32 by omega, show i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      BitVec.getLsbD_of_ge a i (by omega), show i - 32 < 32 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b (i - 32) (by omega),
      show ¬ i - 32 < 32 by omega, show i - 64 < 32 by omega, show i - 32 - 32 = i - 64 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show ¬ i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, show i - 96 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega),
      BitVec.getLsbD_of_ge b (i - 32) (by omega), BitVec.getLsbD_of_ge c (i - 64) (by omega),
      show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega, show i - 32 - 32 - 32 = i - 96 by omega]

/-- `SLI` on one lane: the shifted source over the destination's low `k` bits. -/
theorem ze_sli (u v : BitVec 32) (k : Nat) (hk : k < 32) :
    (ze u &&& ~~~((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k) |||
      (ze v <<< k &&& 4294967295#128 &&& ((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k))) &&& 4294967295#128
      = ze ((u &&& ~~~(BitVec.allOnes 32 <<< k)) ||| v <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h : i < 32
  · by_cases h2 : i < k
    · simp [h, hi, h2]
    · simp [h, hi, h2, show i - k < 32 - k by omega, show i - k < 128 by omega, show i - k < 32 by omega]
  · simp [h]

/-! ## The lane-wise operations -/

def vadd (x y : BitVec 128) : BitVec 128 :=
  P4 (ln x 0 + ln y 0) (ln x 1 + ln y 1) (ln x 2 + ln y 2) (ln x 3 + ln y 3)
def vshr (x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 (ln x 0 >>> k) (ln x 1 >>> k) (ln x 2 >>> k) (ln x 3 >>> k)
def sliL (u v : BitVec 32) (k : Nat) : BitVec 32 := (u &&& ~~~(BitVec.allOnes 32 <<< k)) ||| v <<< k
def vsli (d x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 (sliL (ln d 0) (ln x 0) k) (sliL (ln d 1) (ln x 1) k) (sliL (ln d 2) (ln x 2) k) (sliL (ln d 3) (ln x 3) k)
def vrot (x : BitVec 128) (k : Nat) : BitVec 128 :=
  P4 ((ln x 0).rotateLeft k) ((ln x 1).rotateLeft k) ((ln x 2).rotateLeft k) ((ln x 3).rotateLeft k)
/-- `ext x, x, x, #4j`: lane `i` takes lane `i + j` (mod 4). -/
def vext (x : BitVec 128) (j : Nat) : BitVec 128 :=
  P4 (ln x (j % 4)) (ln x ((j + 1) % 4)) (ln x ((j + 2) % 4)) (ln x ((j + 3) % 4))

theorem fold4 (F : Nat → BitVec 128) :
    List.foldl (fun b a => b ||| F a <<< (a * 32)) 0#128 (List.range' 0 4)
      = F 0 ||| F 1 <<< 32 ||| F 2 <<< 64 ||| F 3 <<< 96 := by
  simp [List.range', List.foldl]

/-! ## `execInstPure` in lane form -/

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_add : execInstPure (.simdThreeSame true false 2#2 rm 0x10#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vadd (V.v rn) (V.v rm))) (pc + 4#64) := by
  simp [execInstPure, zipSimdLanes]
  rw [fold4 (fun a => (CpuState.readVReg128 (mk E V pc) rn >>> (a * 32) &&& 4294967295#128) +
    (CpuState.readVReg128 (mk E V pc) rm >>> (a * 32) &&& 4294967295#128) &&& 4294967295#128)]
  simp only [lnM, ze_add, comb]
  rfl

theorem vx_eor : execInstPure (.simdThreeSame true true 0#2 rm 3#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (V.v rn ^^^ V.v rm)) (pc + 4#64) := by
  simp [execInstPure]; rfl

theorem vx_shr (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 25), (0x5#4, 0x0#3, 24), (0x5#4, 0x4#3, 20), (0x7#4, 0x6#3, 2)]) :
    execInstPure (.simdImmShift true true immh immb 0x00#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vshr (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [execInstPure, mapSimdLanes]
    rw [fold4]
    simp only [lnM, ze_shr, comb]
    rfl

theorem vx_sli (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 7), (0x5#4, 0x0#3, 8), (0x5#4, 0x4#3, 12)]) :
    execInstPure (.simdImmShift true true immh immb 0x0a#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vsli (V.v rd) (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244287#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7) by decide,
      show (4294967168#128 : BitVec 128) = (BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7 by decide, fold4]
    simp only [lnM, ze_sli _ _ 7 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244415#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8) by decide,
      show (4294967040#128 : BitVec 128) = (BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8 by decide, fold4]
    simp only [lnM, ze_sli _ _ 8 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473248255#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12) by decide,
      show (4294963200#128 : BitVec 128) = (BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12 by decide, fold4]
    simp only [lnM, ze_sli _ _ 12 (by omega), comb]
    rfl

end

theorem rev16 (w : BitVec 32) :
    List.foldl (fun b a => b ||| (w >>> (a * 16) &&& 65535#32) <<< ((1 - a) * 16)) 0#32 (List.range' 0 2)
      = w.rotateLeft 16 := by
  simp only [List.range', List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : ∀ j, (65535#32).getLsbD j = decide (j < 16) := by
    intro j
    rw [show (65535#32 : BitVec 32) = (BitVec.allOnes 16).zeroExtend 32 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    by_cases h : j < 16 <;> simp [h]; omega
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero, Bool.false_or, m]
  by_cases h : i < 16
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = true := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    rfl
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = false := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = false := by simp; omega
    have e5 : decide (i - (1 - 0) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4, e5]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    congr 1; omega

theorem ext_bit (x : BitVec 128) (j i : Nat) (hj : j < 4) (hi : i < 128) :
    (BitVec.setWidth 128 ((x ++ x) >>> (32 * j))).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h : 32 * j + i < 128
  · simp [hi, h, Nat.mod_eq_of_lt h]
  · simp [hi, h]; congr 1; omega

theorem vext_bit (x : BitVec 128) (j i : Nat) (_hj : j < 4) (hi : i < 128) :
    (vext x j).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  unfold vext P4 ln
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · rw [if_pos (by omega)]; simp [show i < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_pos (by omega)]; simp [show i - 32 < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp [show i - 32 - 32 < 32 by omega]
    congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp [show i - 32 - 32 - 32 < 32 by omega]
    congr 1; omega

theorem ext_eq (x : BitVec 128) (j : Nat) (hj : j < 4) :
    BitVec.setWidth 128 ((x ++ x) >>> (32 * j)) = vext x j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ext_bit x j i hj hi, vext_bit x j i hj hi]

theorem ext1 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 32) = vext x 1 := ext_eq x 1 (by omega)
theorem ext2 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 64) = vext x 2 := ext_eq x 2 (by omega)
theorem ext3 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 96) = vext x 3 := ext_eq x 3 (by omega)

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_rev32 : execInstPure (.simdTwoRegMisc true true 1#2 0#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vrot (V.v rn) 16)) (pc + 4#64) := by
  simp [execInstPure]
  simp only [rev16]
  rfl

end

/-- `ushr t, #(32 - k)` then `sli t, #k`: a rotation. -/
theorem sli_rot (u : BitVec 32) (k : Nat) (h0 : 0 < k) (hk : k < 32) :
    sliL (u >>> (32 - k)) u k = u.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold sliL
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
  by_cases h : i < k
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = true := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    simp only [e, e2, h, decide_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.or_false, cond_true]
    all_goals (try rw [Nat.mod_eq_of_lt hk])
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = false := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    have e3 : decide (i - k < 32) = true := by simp; omega
    simp only [e, e2, e3, h, decide_false, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.false_or, cond_false]
    all_goals (try rw [Nat.mod_eq_of_lt hk])

end Q794N
end

section
/-!
# q794n: straight-line blocks mixing 32-bit scalar ALU and NEON lane instructions

`vop` reads a vector instruction as a `VOp`; `mf` is the effect of a mixed instruction on the
`Vw` view; `kmix` steps through a block of them.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Mixed instructions -/

/-! ## Stepping through a mixed block -/

end Q794N
end

section
/-!
# q794n: one NEON thread of four row vectors computes ChaCha double rounds

A thread holds the rows `A B C D` of a ChaCha state (lane `j` of row `r` is word `4 r + j`) and a
scratch register `T`. `half` is the column (or diagonal) round on all four lanes at once; the `ext`s
between rotate the rows so that the second `half` works on the diagonals.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-! ## Lanes of the vector operations -/

theorem four (j : Nat) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem ln_vadd (x y : BitVec 128) (j : Nat) (hj : j < 4) : ln (vadd x y) j = ln x j + ln y j := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vadd]

theorem ln_xor (x y : BitVec 128) (j : Nat) : ln (x ^^^ y) j = ln x j ^^^ ln y j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [ln, BitVec.getLsbD_extractLsb', hi]

theorem ln_vrot (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vrot x k) j = (ln x j).rotateLeft k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vrot]

theorem ln_vshr (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vshr x k) j = ln x j >>> k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vshr]

theorem ln_vsli (x y : BitVec 128) (k j : Nat) (hj : j < 4) :
    ln (vsli x y k) j = sliL (ln x j) (ln y j) k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vsli]

theorem ln_vext (x : BitVec 128) (s j : Nat) (hj : j < 4) : ln (vext x s) j = ln x ((s + j) % 4) := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vext]

theorem sli12 (u : BitVec 32) : sliL (u >>> 20) u 12 = u.rotateLeft 12 := sli_rot u 12 (by omega) (by omega)
theorem sli7 (u : BitVec 32) : sliL (u >>> 25) u 7 = u.rotateLeft 7 := sli_rot u 7 (by omega) (by omega)

/-! ## The thread template -/

/-- Five distinct registers. -/
structure Dist (a b c d t : BitVec 5) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  a_t : a ≠ t
  bc : b ≠ c
  bd : b ≠ d
  bt : b ≠ t
  cd : c ≠ d
  ct : c ≠ t
  dt : d ≠ t

/-- Lane `j` of the four rows after a quarter round on every lane. -/
def qrl (A B C D : BitVec 128) (j : Nat) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  quarterRound (ln A j) (ln B j) (ln C j) (ln D j)

def qA (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).1 (qrl A B C D 1).1 (qrl A B C D 2).1 (qrl A B C D 3).1
def qB (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.1 (qrl A B C D 1).2.1 (qrl A B C D 2).2.1 (qrl A B C D 3).2.1
def qC (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.2.1 (qrl A B C D 1).2.2.1 (qrl A B C D 2).2.2.1 (qrl A B C D 3).2.2.1
def qD (A B C D : BitVec 128) : BitVec 128 :=
  P4 (qrl A B C D 0).2.2.2 (qrl A B C D 1).2.2.2 (qrl A B C D 2).2.2.2 (qrl A B C D 3).2.2.2

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t) (v : BitVec 5 → BitVec 128)
include h

end

/-- The sixteen words of a thread. -/
def rows (A B C D : BitVec 128) : List (BitVec 32) :=
  [ln A 0, ln A 1, ln A 2, ln A 3, ln B 0, ln B 1, ln B 2, ln B 3,
   ln C 0, ln C 1, ln C 2, ln C 3, ln D 0, ln D 1, ln D 2, ln D 3]

theorem qround_eq (st : List (BitVec 32)) (x y z w : Nat) : qround st x y z w =
    (((st.set x (quarterRound st[x]! st[y]! st[z]! st[w]!).1).set y
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.1).set z
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.1).set w
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.2 := rfl

/-- The double round on the rows, as the code leaves them. -/
def drA (A B C D : BitVec 128) : BitVec 128 :=
  qA (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)
def drB (A B C D : BitVec 128) : BitVec 128 :=
  vext (qB (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 3
def drC (A B C D : BitVec 128) : BitVec 128 :=
  vext (qC (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 2
def drD (A B C D : BitVec 128) : BitVec 128 :=
  vext (qD (qA A B C D) (vext (qB A B C D) 1) (vext (qC A B C D) 2) (vext (qD A B C D) 3)) 1

theorem dr_rows (A B C D : BitVec 128) :
    rows (drA A B C D) (drB A B C D) (drC A B C D) (drD A B C D) = innerBlock (rows A B C D) := by
  simp only [rows, drA, drB, drC, drD, innerBlock, qround_eq]
  simp [qA, qB, qC, qD, qrl, ln_vext]

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t)
include h

end

/-! ## Projecting a block onto the registers of one thread -/

end Q794N
end

section
/-!
# q794 open kernel: a functional model of the register-only shapes

`G` is the part of the machine state the register-only shapes read and write (GPRs, vector
registers, flags). `Op.ev` is the effect of a shape on it; `ev_ok` says `execInstPure` agrees.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O


structure G where
  r : BitVec 5 → BitVec 64
  v : BitVec 5 → BitVec 128
  ps : PState

def G.of (s : State) : G := ⟨s.regs.regs, s.vregs.regs, s.pstate⟩

def G.wr (g : G) (d : BitVec 5) (x : BitVec 64) : G := ⟨fun i => if i = d then x else g.r i, g.v, g.ps⟩
def G.wv (g : G) (d : BitVec 5) (x : BitVec 128) : G := ⟨g.r, fun i => if i = d then x else g.v i, g.ps⟩
def G.wf (g : G) (ps : PState) : G := ⟨g.r, g.v, ps⟩

/-- Byte table lookup with one table register, as `simdTbl` computes it. -/
def tblF (vr : BitVec 5 → BitVec 128) (rn rm : BitVec 5) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:16] do
      let idx := ((vr rm >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 :=
        if idx < 16 * 1 then ((vr (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
        else 0#128
      acc := acc ||| (b <<< (i * 8))
    return acc

def Op.ev : Op → G → G
  | .vadd d n m, g => g.wv d (Q794N.vadd (g.v n) (g.v m))
  | .veor d n m, g => g.wv d (g.v n ^^^ g.v m)
  | .vand d n m, g => g.wv d (g.v n &&& g.v m)
  | .vorr d n m, g => g.wv d (g.v n ||| g.v m)
  | .ushr20 d n, g => g.wv d (Q794N.vshr (g.v n) 20)
  | .sli12 d n, g => g.wv d (Q794N.vsli (g.v d) (g.v n) 12)
  | .ushr25 d n, g => g.wv d (Q794N.vshr (g.v n) 25)
  | .sli7 d n, g => g.wv d (Q794N.vsli (g.v d) (g.v n) 7)
  | .rev32 d n, g => g.wv d (Q794N.vrot (g.v n) 16)
  | .tbl d n m, g => g.wv d (tblF g.v n m)
  | .ext d n m imm, g => g.wv d (((g.v m ++ g.v n) >>> (imm.toNat * 8)).truncate 128)
  | .umov0 d n, g => g.wr d ((getSimdLane (g.v n) 64 0).truncate 64)
  | .umov1 d n, g => g.wr d ((getSimdLane (g.v n) 64 1).truncate 64)
  | .adds d n m, g => (g.wr d (AddWithCarry64 (g.r n) (g.r m) false).1).wf (AddWithCarry64 (g.r n) (g.r m) false).2
  | .adcs d n m, g => (g.wr d (AddWithCarry64 (g.r n) (g.r m) g.ps.c).1).wf (AddWithCarry64 (g.r n) (g.r m) g.ps.c).2
  | .adc d n m, g => g.wr d (AddWithCarry64 (g.r n) (g.r m) g.ps.c).1
  | .adcz d n, g => g.wr d (AddWithCarry64 (g.r n) 0#64 g.ps.c).1
  | .sbcs d n m, g =>
    (g.wr d (AddWithCarry64 (g.r n) (~~~(g.r m)) g.ps.c).1).wf (AddWithCarry64 (g.r n) (~~~(g.r m)) g.ps.c).2
  | .addsi d n imm, g => (g.wr d (AddWithCarry64 (g.r n) (imm.zeroExtend 64) false).1).wf
      (AddWithCarry64 (g.r n) (imm.zeroExtend 64) false).2
  | .neg d m, g => g.wr d (AddWithCarry64 0#64 (~~~(g.r m)) true).1
  | .mul d n m, g => g.wr d (g.r n * g.r m)
  | .umulh d n m, g => g.wr d ((((g.r n).zeroExtend 128 * (g.r m).zeroExtend 128) >>> 64).truncate 64)
  | .andi d n mask, g => g.wr d (g.r n &&& mask)
  | .orrz d mask, g => g.wr d mask
  | .extr d n m lsb, g => g.wr d (((g.r n ++ g.r m : BitVec 128) >>> (lsb % 64)).truncate 64)
  | .ubfm d n immr imms, g => g.wr d (evalBitfield .W64 .UBFM (g.r d) (g.r n) immr imms)
  | .movz d imm, g => g.wr d (imm.zeroExtend 64)
  | .mov d m, g => g.wr d (g.r m)
  | .csel d n m c, g => g.wr d (if ConditionHolds c g.ps then g.r n else g.r m)
  | .nop, g => g
  | _, g => g

/-- The shapes `ev` models (with no GPR operand `31`). -/
def Op.evOk : Op → Bool
  | .vadd .. | .veor .. | .vand .. | .vorr .. | .ushr20 .. | .sli12 .. | .ushr25 .. | .sli7 ..
  | .rev32 .. | .tbl .. | .ext .. | .nop => true
  | .umov0 d _ | .umov1 d _ | .orrz d _ | .movz d _ => d != 31#5
  | .adds d n m | .adcs d n m | .adc d n m | .sbcs d n m | .mul d n m | .umulh d n m
  | .extr d n m _ | .csel d n m _ => d != 31#5 && n != 31#5 && m != 31#5
  | .adcz d n | .andi d n _ | .ubfm d n _ _ | .addsi d n _ | .neg d n | .mov d n =>
    d != 31#5 && n != 31#5
  | _ => false

theorem G.of_setVr (s : State) (d : BitVec 5) (x : BitVec 128) (pc : BitVec 64) :
    G.of (Q772.Poly.mk s (setVr (ofState s) d x) pc) = (G.of s).wv d x := rfl

theorem ev_ok (op : Op) (h : op.evOk = true) (s : State) :
    G.of (execInstPure op.instr s) = op.ev (G.of s) := by
  have hm : s = Q772.Poly.mk s (ofState s) s.pc := rfl
  cases op
  case vadd d n m =>
    rw [hm, Op.instr, Q794N.vx_add, G.of_setVr]; rfl
  case veor d n m =>
    rw [hm, Op.instr, Q794N.vx_eor, G.of_setVr]; rfl
  case vand d n m =>
    simp [Op.instr, execInstPure]; rfl
  case vorr d n m =>
    simp [Op.instr, execInstPure]; rfl
  case ushr20 d n =>
    rw [hm, Op.instr, Q794N.vx_shr _ _ _ _ _ _ _ 20 (by decide), G.of_setVr]; rfl
  case ushr25 d n =>
    rw [hm, Op.instr, Q794N.vx_shr _ _ _ _ _ _ _ 25 (by decide), G.of_setVr]; rfl
  case sli12 d n =>
    rw [hm, Op.instr, Q794N.vx_sli _ _ _ _ _ _ _ 12 (by decide), G.of_setVr]; rfl
  case sli7 d n =>
    rw [hm, Op.instr, Q794N.vx_sli _ _ _ _ _ _ _ 7 (by decide), G.of_setVr]; rfl
  case rev32 d n =>
    rw [hm, Op.instr, Q794N.vx_rev32, G.of_setVr]; rfl
  case tbl d n m =>
    simp only [Op.instr, execInstPure]; rfl
  case ext d n m imm =>
    simp only [Op.instr, execInstPure, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false,
      if_true]; rfl
  case nop => simp only [Op.instr, execInstPure]; rfl
  case adds d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case adcs d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case adc d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case sbcs d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case mul d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case umulh d n m =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case extr d n m lsb =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e1 : (n == 31#5) = false := by simpa using h2
    have e2 : (m == 31#5) = false := by simpa using h3
    have e3 : (d == 31#5) = false := by simpa using h1
    simp only [Op.instr, execInstPure]
    simp only [CpuState.readReg64, e1, e2, e3, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
      if_false, Bool.false_eq_true]
    rfl
  case csel d n m c =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, h3, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case adcz d n =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case andi d n mask =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case ubfm d n immr imms =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case addsi d n imm =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case neg d n =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case mov d n =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, h2, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case umov0 d n =>
    simp only [Op.evOk, bne_iff_ne, ne_eq] at h
    have e3 : (d == 31#5) = false := by simpa using h
    simp (config := { decide := true }) only [Op.instr, execInstPure, if_true, if_false, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.false_eq_true]
    simp only [CpuState.writeReg, CpuState.writeReg64, Reg.fromZRBits, e3, if_false, Bool.false_eq_true,
      CpuState.advancePC]
    rfl
  case umov1 d n =>
    simp only [Op.evOk, bne_iff_ne, ne_eq] at h
    have e3 : (d == 31#5) = false := by simpa using h
    simp (config := { decide := true }) only [Op.instr, execInstPure, if_true, if_false, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.false_eq_true]
    simp only [CpuState.writeReg, CpuState.writeReg64, Reg.fromZRBits, e3, if_false, Bool.false_eq_true,
      CpuState.advancePC]
    rfl
  case orrz d mask =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have h1 := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  case movz d imm =>
    simp only [Op.evOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have h1 := h
    simp only [Op.instr, execInstPure, execAddSubShift, execAddSubCarry, execDataProc3, execLogicalImm,
      execLogicalShift, execBitfield, execMoveWide, execCondSelect, execAddSubImm, CpuState.readReg,
      CpuState.readReg64, CpuState.readReg32, Reg.fromZRBits,
      evalAddSub, evalLogical, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, if_false,
      Bool.false_eq_true, if_true, beq_iff_eq, h1, CpuState.writeReg, CpuState.advancePC,
      CpuState.setPState, CpuState.writeReg64, G.of, Op.ev, G.wr, G.wf, RegFile.read, RegFile.write]
    try simp only [BitVec.zero_add, BitVec.zero_or]
    try rfl
  all_goals simp [Op.evOk] at h

end Q794O

namespace Q794O

def run (l : List Op) (g : G) : G := l.foldl (fun g o => o.ev g) g

theorem run_ok (l : List Op) (h : l.all Op.evOk = true) (s : State) :
    G.of (l.foldl (fun s op => execInstPure op.instr s) s) = run l (G.of s) := by
  induction l generalizing s with
  | nil => rfl
  | cons o l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, run]
    rw [ih h.2, ← ev_ok o h.1 s]
    rfl

theorem run_append (l₁ l₂ : List Op) (g : G) : run (l₁ ++ l₂) g = run l₂ (run l₁ g) := by
  simp [run, List.foldl_append]

theorem run_cons (o : Op) (l : List Op) (g : G) : run (o :: l) g = run l (o.ev g) := rfl

@[simp] theorem G.wr_r (g : G) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    (g.wr d x).r j = if j = d then x else g.r j := rfl
@[simp] theorem G.wr_v (g : G) (d : BitVec 5) (x : BitVec 64) : (g.wr d x).v = g.v := rfl
@[simp] theorem G.wr_ps (g : G) (d : BitVec 5) (x : BitVec 64) : (g.wr d x).ps = g.ps := rfl
@[simp] theorem G.wv_r (g : G) (d : BitVec 5) (x : BitVec 128) : (g.wv d x).r = g.r := rfl
@[simp] theorem G.wv_v (g : G) (d : BitVec 5) (x : BitVec 128) (j : BitVec 5) :
    (g.wv d x).v j = if j = d then x else g.v j := rfl
@[simp] theorem G.wv_ps (g : G) (d : BitVec 5) (x : BitVec 128) : (g.wv d x).ps = g.ps := rfl
@[simp] theorem G.wf_r (g : G) (ps : PState) : (g.wf ps).r = g.r := rfl
@[simp] theorem G.wf_v (g : G) (ps : PState) : (g.wf ps).v = g.v := rfl
@[simp] theorem G.wf_ps (g : G) (ps : PState) : (g.wf ps).ps = ps := rfl

theorem G.of_r (s : State) (j : BitVec 5) : (G.of s).r j = s.regs.read j := rfl
theorem G.of_v (s : State) (j : BitVec 5) : (G.of s).v j = s.vregs.read j := rfl

/-- A block's value of a register, read through `run`. -/
theorem blk_r {l : List Op} (h : l.all Op.evOk = true) {s t : State}
    (he : t = l.foldl (fun s op => execInstPure op.instr s) s) (j : BitVec 5) :
    t.regs.read j = (run l (G.of s)).r j := by
  rw [← G.of_r, he, run_ok l h]

theorem blk_v {l : List Op} (h : l.all Op.evOk = true) {s t : State}
    (he : t = l.foldl (fun s op => execInstPure op.instr s) s) (j : BitVec 5) :
    t.vregs.read j = (run l (G.of s)).v j := by
  rw [← G.of_v, he, run_ok l h]

end Q794O
end

section
/-!
# q772 AEAD kernels: the Poly1305 block of the stitched kernels

The kernels keep the Poly1305 accumulator in three 64-bit limbs `x8, x9, x10` and `r` in
`x16, x17`. After `m + 2^128` has been added, 28 instructions multiply by `r` and reduce.
`mulRed` is that computation on the limbs, as the instructions perform it; `mulRed_spec` says it
is multiplication by `r` modulo `2^130 - 5`, with the bound that keeps the next block exact.
-/

namespace Q772.Kern

open Poly1305Boringssl

set_option linter.unusedVariables false

theorem chain (p0 p1 q0 q1 s t0 t1 u0 u1 v : Nat)
    (hp0 : p0 < 2 ^ 64) (hp1 : p1 < 2 ^ 60) (hq0 : q0 < 2 ^ 64) (hq1 : q1 < 2 ^ 60)
    (hs : s < 2 ^ 63) (ht0 : t0 < 2 ^ 64) (ht1 : t1 < 2 ^ 60) (hu0 : u0 < 2 ^ 64)
    (hu1 : u1 < 2 ^ 60) (hv : v < 2 ^ 63)
    (a12 c1 a13 c2 b12 c3 a14 c4 a10 c5 w13 c6 d14 c7 e8 c8 ex e9 c9 f8 c10 f9 c11 f10 c12
      w4 wm d4 dm : Nat)
    (h1 : a12 + 2 ^ 64 * c1 = p1 + q0) (g1 : a12 < 2 ^ 64)
    (h2 : a13 + 2 ^ 64 * c2 = s + q1 + c1) (g2 : a13 < 2 ^ 64)
    (h3 : b12 + 2 ^ 64 * c3 = a12 + t0) (g3 : b12 < 2 ^ 64)
    (h4 : a14 + 2 ^ 64 * c4 = u0 + t1 + c3) (g4 : a14 < 2 ^ 64)
    (h5 : a10 + 2 ^ 64 * c5 = v + u1 + c4) (g5 : a10 < 2 ^ 64)
    (h6 : w13 + 2 ^ 64 * c6 = a13 + a14) (g6 : w13 < 2 ^ 64)
    (h7 : d14 + 2 ^ 64 * c7 = a10 + c6) (g7 : d14 < 2 ^ 64)
    (hw : w13 = 4 * w4 + wm) (gw : wm < 4)
    (hd : d14 = 4 * d4 + dm) (gd : dm < 4)
    (h8 : e8 + 2 ^ 64 * c8 = 4 * w4 + p0) (g8 : e8 < 2 ^ 64)
    (hx : ex = w4 + 2 ^ 62 * dm)
    (h9 : e9 + 2 ^ 64 * c9 = d14 + d4 + c8) (g9 : e9 < 2 ^ 64)
    (h10 : f8 + 2 ^ 64 * c10 = e8 + ex) (g10 : f8 < 2 ^ 64)
    (h11 : f9 + 2 ^ 64 * c11 = e9 + b12 + c10) (g11 : f9 < 2 ^ 64)
    (h12 : f10 + 2 ^ 64 * c12 = wm + c11) :
    f8 + 2 ^ 64 * f9 + 2 ^ 128 * f10 + 2 ^ 192 * c12 + (w4 + 2 ^ 62 * d14) * (2 ^ 130 - 5) =
        (p0 + 2 ^ 64 * p1) + 2 ^ 64 * ((q0 + 2 ^ 64 * q1) + (t0 + 2 ^ 64 * t1)) +
          2 ^ 128 * (s + (u0 + 2 ^ 64 * u1)) + 2 ^ 192 * v ∧
      c2 = 0 ∧ c5 = 0 ∧ c7 = 0 ∧ c12 = 0 ∧ f10 < 8 ∧
      f8 + 2 ^ 64 * f9 + 2 ^ 128 * f10 < 2 ^ 130 + 2 ^ 128 := by
  have hc1 : c1 ≤ 1 := by linarith
  have hc2 : c2 = 0 := by linarith
  have hc3 : c3 ≤ 1 := by linarith
  have hc4 : c4 ≤ 1 := by linarith
  have hc5 : c5 = 0 := by linarith
  have hc6 : c6 ≤ 1 := by linarith
  have hc7 : c7 = 0 := by linarith
  have hd4 : d4 < 2 ^ 62 := by linarith
  have hc8 : c8 ≤ 1 := by linarith
  have hc9 : c9 = 0 := by linarith
  have hc10 : c10 ≤ 1 := by linarith
  have hc11 : c11 ≤ 1 := by linarith
  have hc12 : c12 = 0 := by linarith
  have hf10 : f10 < 8 := by linarith
  refine ⟨?_, hc2, hc5, hc7, hc12, hf10, ?_⟩
  · have : (2:Nat) ^ 130 - 5 = 2 ^ 130 - 5 := rfl
    subst hc2 hc5 hc7 hc12
    zify [show 5 ≤ 2 ^ 130 by norm_num] at *
    norm_num at *
    linarith
  · linarith


abbrev B64 := BitVec 64

def hiMul (a b : B64) : B64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)
def add3 (a b : B64) (c : Nat) : B64 := BitVec.ofNat 64 (a.toNat + b.toNat + c)

/-- The 28 instructions after `m + 2^128` is added, as a relation between the limbs before
(`h`, with `r`) and after (`f8 f9 f10`): every intermediate register and carry flag is named. -/
def MR (h0 h1 h2 r0 r1 f8 f9 f10 : B64) : Prop :=
  ∃ (p0 p1 q0 q1 s t0 t1 u0 u1 v a12 a13 b12 a14 a10 w13 d14 e8 ex e9 : B64)
    (c1 c3 c4 c6 c8 c10 c11 : Nat),
  p0 = h0 * r0 ∧ p1 = hiMul h0 r0 ∧ q0 = h1 * r0 ∧ q1 = hiMul h1 r0 ∧ s = h2 * r0 ∧
  t0 = h0 * r1 ∧ t1 = hiMul h0 r1 ∧ u0 = h1 * r1 ∧ u1 = hiMul h1 r1 ∧ v = h2 * r1 ∧
  c1 = (p1.toNat + q0.toNat) / 2 ^ 64 ∧ a12 = add3 p1 q0 0 ∧
  a13 = add3 s q1 c1 ∧
  b12 = add3 a12 t0 0 ∧ c3 = (a12.toNat + t0.toNat) / 2 ^ 64 ∧
  a14 = add3 u0 t1 c3 ∧ c4 = (u0.toNat + t1.toNat + c3) / 2 ^ 64 ∧
  a10 = add3 v u1 c4 ∧
  w13 = add3 a13 a14 0 ∧ c6 = (a13.toNat + a14.toNat) / 2 ^ 64 ∧
  d14 = add3 a10 0 c6 ∧
  e8 = add3 (w13 &&& 0xfffffffffffffffc#64) p0 0 ∧
  c8 = ((w13 &&& 0xfffffffffffffffc#64).toNat + p0.toNat) / 2 ^ 64 ∧
  ex = ((d14 ++ w13) >>> 2).truncate 64 ∧
  e9 = add3 d14 (d14 >>> 2) c8 ∧
  f8 = add3 e8 ex 0 ∧ c10 = (e8.toNat + ex.toNat) / 2 ^ 64 ∧
  f9 = add3 e9 b12 c10 ∧ c11 = (e9.toNat + b12.toNat + c10) / 2 ^ 64 ∧
  f10 = add3 (w13 &&& 0x3#64) 0 c11

/-- The value of three limbs. -/
def val3 (a b c : B64) : Nat := a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat

theorem toNat_add3 (a b : B64) (c : Nat) : (add3 a b c).toNat = (a.toNat + b.toNat + c) % 2 ^ 64 := by
  simp [add3]

theorem toNat_hiMul (a b : B64) : (hiMul a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold hiMul
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  exact Nat.div_lt_of_lt_mul this

theorem toNat_extr2 (a b : B64) :
    (((a ++ b : BitVec 128) >>> 2).truncate 64).toNat = b.toNat / 4 + 2 ^ 62 * (a.toNat % 4) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_and3 (a : B64) : (a &&& 0x3#64).toNat = a.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 2

theorem toNat_andn3 (a : B64) : (a &&& 0xfffffffffffffffc#64).toNat = a.toNat / 4 * 4 := by
  have e : a &&& 0xfffffffffffffffc#64 = (a >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have c : (0xfffffffffffffffc#64 : B64).getLsbD i = decide (2 ≤ i) := by
      have : ∀ j : Fin 64, (0xfffffffffffffffc#64 : B64).getLsbD j.val = decide (2 ≤ j.val) := by decide
      exact this ⟨i, hi⟩
    rw [BitVec.getLsbD_and, c, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 2 ≤ i
    · simp [h, hi, show ¬ i < 2 by omega, show 2 + (i - 2) = i by omega]
    · simp [h, show i < 2 by omega]
  have := a.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  omega

theorem toNat_mul64 (a b : B64) : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := BitVec.toNat_mul a b

theorem MR_spec (h0 h1 h2 r0 r1 f8 f9 f10 : B64) (hh : h2.toNat < 8) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) (m : MR h0 h1 h2 r0 r1 f8 f9 f10) :
    val3 f8 f9 f10 % p1305 = val3 h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) % p1305 ∧
    f10.toNat < 8 ∧ val3 f8 f9 f10 < 2 ^ 130 + 2 ^ 128 := by
  obtain ⟨p0, p1, q0, q1, s, t0, t1, u0, u1, v, a12, a13, b12, a14, a10, w13, d14, e8, ex, e9,
    c1, c3, c4, c6, c8, c10, c11, ep0, ep1, eq0, eq1, es, et0, et1, eu0, eu1, ev, ec1, ea12, ea13,
    eb12, ec3, ea14, ec4, ea10, ew13, ec6, ed14, ee8, ec8, eex, ee9, ef8, ec10, ef9, ec11, ef10⟩ := m
  have m60 : ∀ a b : B64, b.toNat < 2 ^ 60 → a.toNat * b.toNat / 2 ^ 64 < 2 ^ 60 := by
    intro a b hb
    have := Nat.mul_lt_mul'' a.isLt hb
    exact Nat.div_lt_of_lt_mul this
  have m63 : ∀ a b : B64, a.toNat < 8 → b.toNat < 2 ^ 60 → a.toNat * b.toNat < 2 ^ 63 := by
    intro a b ha hb
    have := Nat.mul_lt_mul'' ha hb
    omega
  have z : (0 : B64).toNat = 0 := rfl
  have tp0 : p0.toNat = h0.toNat * r0.toNat % 2 ^ 64 := by rw [ep0, toNat_mul64]
  have tq0 : q0.toNat = h1.toNat * r0.toNat % 2 ^ 64 := by rw [eq0, toNat_mul64]
  have tt0 : t0.toNat = h0.toNat * r1.toNat % 2 ^ 64 := by rw [et0, toNat_mul64]
  have tu0 : u0.toNat = h1.toNat * r1.toNat % 2 ^ 64 := by rw [eu0, toNat_mul64]
  have ts : s.toNat = h2.toNat * r0.toNat := by
    rw [es, toNat_mul64]; exact Nat.mod_eq_of_lt (by have := m63 _ _ hh hr0; omega)
  have tv : v.toNat = h2.toNat * r1.toNat := by
    rw [ev, toNat_mul64]; exact Nat.mod_eq_of_lt (by have := m63 _ _ hh hr1; omega)
  have tp1 : p1.toNat = h0.toNat * r0.toNat / 2 ^ 64 := by rw [ep1, toNat_hiMul]
  have tq1 : q1.toNat = h1.toNat * r0.toNat / 2 ^ 64 := by rw [eq1, toNat_hiMul]
  have tt1 : t1.toNat = h0.toNat * r1.toNat / 2 ^ 64 := by rw [et1, toNat_hiMul]
  have tu1 : u1.toNat = h1.toNat * r1.toNat / 2 ^ 64 := by rw [eu1, toNat_hiMul]
  have bp1 := m60 h0 r0 hr0
  have bq1 := m60 h1 r0 hr0
  have bt1 := m60 h0 r1 hr1
  have bu1 := m60 h1 r1 hr1
  have bs := m63 _ _ hh hr0
  have bv := m63 _ _ hh hr1
  have prod : val3 h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) =
      (p0.toNat + 2 ^ 64 * p1.toNat) + 2 ^ 64 * ((q0.toNat + 2 ^ 64 * q1.toNat) +
        (t0.toNat + 2 ^ 64 * t1.toNat)) +
      2 ^ 128 * (s.toNat + (u0.toNat + 2 ^ 64 * u1.toNat)) + 2 ^ 192 * v.toNat := by
    rw [tp0, tq0, tt0, tu0, ts, tv, tp1, tq1, tt1, tu1]
    simp only [Nat.mod_add_div]
    unfold val3
    ring
  have ta12 := toNat_add3 p1 q0 0
  have ta13 := toNat_add3 s q1 c1
  have tb12 := toNat_add3 a12 t0 0
  have ta14 := toNat_add3 u0 t1 c3
  have ta10 := toNat_add3 v u1 c4
  have tw13 := toNat_add3 a13 a14 0
  have td14 := toNat_add3 a10 0 c6
  have te8 := toNat_add3 (w13 &&& 0xfffffffffffffffc#64) p0 0
  have te9 := toNat_add3 d14 (d14 >>> 2) c8
  have tf8 := toNat_add3 e8 ex 0
  have tf9 := toNat_add3 e9 b12 c10
  have tf10 := toNat_add3 (w13 &&& 0x3#64) 0 c11
  rw [← ea12] at ta12
  rw [← ea13] at ta13
  rw [← eb12] at tb12
  rw [← ea14] at ta14
  rw [← ea10] at ta10
  rw [← ew13] at tw13
  rw [← ed14] at td14
  rw [← ee8] at te8
  rw [← ee9] at te9
  rw [← ef8] at tf8
  rw [← ef9] at tf9
  rw [← ef10] at tf10
  rw [toNat_andn3] at te8 ec8 
  rw [toNat_and3] at tf10
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at te9
  have tex : ex.toNat = w13.toNat / 4 + 2 ^ 62 * (d14.toNat % 4) := by rw [eex, toNat_extr2]
  have z' : (0 : B64).toNat = 0 := rfl
  have bw := w13.isLt
  have bd := d14.isLt
  have bp1' : p1.toNat < 2 ^ 60 := by rw [tp1]; exact bp1
  have bq1' : q1.toNat < 2 ^ 60 := by rw [tq1]; exact bq1
  have bt1' : t1.toNat < 2 ^ 60 := by rw [tt1]; exact bt1
  have bu1' : u1.toNat < 2 ^ 60 := by rw [tu1]; exact bu1
  have bs' : s.toNat < 2 ^ 63 := by rw [ts]; exact bs
  have bv' : v.toNat < 2 ^ 63 := by rw [tv]; exact bv
  have a12l := a12.isLt
  have a13l := a13.isLt
  have a14l := a14.isLt
  have a10l := a10.isLt
  have b12l := b12.isLt
  have e8l := e8.isLt
  have e9l := e9.isLt
  have f8l := f8.isLt
  have f9l := f9.isLt
  have t0l := t0.isLt
  have q0l := q0.isLt
  have u0l := u0.isLt
  have p0l := p0.isLt
  have bw := w13.isLt
  have bd := d14.isLt
  have hc1 : c1 < 2 := by clear * - ec1 bp1' q0l; rw [ec1]; omega
  have hc3 : c3 < 2 := by clear * - ec3 a12l t0l; rw [ec3]; omega
  have hc4 : c4 < 2 := by clear * - ec4 u0l bt1' hc3; rw [ec4]; omega
  have hc6 : c6 < 2 := by clear * - ec6 a13l a14l; rw [ec6]; omega
  have hc8 : c8 < 2 := by
    clear * - ec8 te8 bw p0l; rw [ec8]; omega
  have hc10 : c10 < 2 := by clear * - ec10 e8l tex bw bd; rw [ec10]; omega
  have hc11 : c11 < 2 := by clear * - ec11 e9l b12l hc10; rw [ec11]; omega
  have hn13 : s.toNat + q1.toNat + c1 < 2 ^ 64 := by clear * - bs' bq1' hc1; omega
  have hn10 : v.toNat + u1.toNat + c4 < 2 ^ 63 + 2 ^ 61 := by clear * - bv' bu1' hc4; omega
  have e13 : a13.toNat = s.toNat + q1.toNat + c1 := by
    rw [ta13]; exact Nat.mod_eq_of_lt hn13
  have e10 : a10.toNat = v.toNat + u1.toNat + c4 := by
    rw [ta10]; exact Nat.mod_eq_of_lt (by omega)
  have a13b : a13.toNat < 2 ^ 63 + 2 ^ 61 := by clear * - e13 bs' bq1' hc1; omega
  have hd14e : d14.toNat = a10.toNat + c6 := by
    rw [td14, z]; exact Nat.mod_eq_of_lt (by clear * - e10 hn10 hc6; omega)
  have hd14l : d14.toNat < 2 ^ 63 + 2 ^ 61 + 1 := by clear * - hd14e e10 hn10 hc6; omega
  have cs : ∀ x : Nat, x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64) = x := fun x => Nat.mod_add_div x _
  have key := chain p0.toNat p1.toNat q0.toNat q1.toNat s.toNat t0.toNat t1.toNat u0.toNat
    u1.toNat v.toNat p0l bp1' q0l bq1' bs' t0l bt1' u0l bu1' bv'
    a12.toNat c1 a13.toNat 0 b12.toNat c3 a14.toNat c4 a10.toNat 0
    w13.toNat c6 d14.toNat 0 e8.toNat c8 ex.toNat e9.toNat 0 f8.toNat c10 f9.toNat c11 f10.toNat 0
    (w13.toNat / 4) (w13.toNat % 4) (d14.toNat / 4) (d14.toNat % 4)
    (by rw [ta12, ec1, Nat.add_zero]; exact cs _) a12l
    (by rw [e13, Nat.mul_zero, Nat.add_zero]) a13l
    (by rw [tb12, ec3, Nat.add_zero]; exact cs _) b12l
    (by rw [ta14, ec4]; exact cs _) a14l
    (by rw [e10, Nat.mul_zero, Nat.add_zero]) a10l
    (by rw [tw13, ec6, Nat.add_zero]; exact cs _) bw
    (by rw [hd14e, Nat.mul_zero, Nat.add_zero]) bd (by clear * -; omega) (Nat.mod_lt _ (by norm_num)) (by clear * -; omega) (Nat.mod_lt _ (by norm_num))
    (by rw [te8, ec8, Nat.add_zero, Nat.mul_comm 4]; exact cs _) e8l tex
    (by
      have : e9.toNat = d14.toNat + d14.toNat / 4 + c8 := by
        rw [te9]; exact Nat.mod_eq_of_lt (by clear * - hd14l hc8; omega)
      rw [this, Nat.mul_zero, Nat.add_zero])
    e9l
    (by rw [tf8, ec10, Nat.add_zero]; exact cs _) f8l
    (by rw [tf9, ec11]; exact cs _) f9l
    (by
      have : f10.toNat = w13.toNat % 4 + c11 := by
        rw [tf10, z]; exact Nat.mod_eq_of_lt (by clear * - hc11 bw; omega)
      rw [this, Nat.mul_zero, Nat.add_zero])
  obtain ⟨k1, -, -, -, -, k2, k3⟩ := key
  refine ⟨?_, ?_, ?_⟩
  · have : val3 f8 f9 f10 + (w13.toNat / 4 + 2 ^ 62 * d14.toNat) * p1305 =
        val3 h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) := by
      rw [prod]; unfold val3; simp only [p1305]
      clear * - k1; omega
    rw [← this, Nat.add_mul_mod_self_right]
  · exact k2
  · unfold val3; clear * - k3; omega

end Q772.Kern
end

section
/-!
# q794 open kernel: the Poly1305 block on the functional model

`PB` is the 29-instruction block (add `m + 2^128`, multiply by `r`, partial reduction). `pb_spec`:
on the limbs `x8 x9 x10` it is `h ↦ (h + m + 2^128) r (mod 2^130 - 5)`, with the bound that keeps
the next block exact.
-/

open Arm64 ChachaPolyCt Q772 Q772.Kern Poly1305Boringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem awc_fst (x y : BitVec 64) (c : Bool) : (AddWithCarry64 x y c).1 = add3 x y c.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  cases c <;> simp [AddWithCarry64, add3, BitVec.toNat_add, BitVec.toNat_setWidth] <;> omega

theorem awc_c (x y : BitVec 64) (c : Bool) :
    (AddWithCarry64 x y c).2.c.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  cases c <;> simp [AddWithCarry64, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth,
    Bool.toNat, Bool.cond_decide] <;> split <;> omega

theorem umulh_eq (a b : BitVec 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = hiMul a b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_hiMul]
  have ha := a.isLt; have hb := b.isLt
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' ha hb; simpa using this
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt hab]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))

theorem ubfm_lsr2 (d x : BitVec 64) : evalBitfield .W64 .UBFM d x 2 63 = x >>> 2 := rfl

theorem extr2 (a b : BitVec 64) :
    (((a ++ b : BitVec 128) >>> (2 % 64)).truncate 64) = ((a ++ b : BitVec 128) >>> 2).truncate 64 := rfl

/-- The Poly1305 block. -/
def PB : List Op := [.adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5, .adc 10#5 10#5 15#5, .mul 11#5 8#5 16#5,
  .umulh 12#5 8#5 16#5, .mul 13#5 9#5 16#5, .umulh 14#5 9#5 16#5, .adds 12#5 12#5 13#5, .mul 13#5 10#5 16#5,
  .adc 13#5 13#5 14#5, .mul 14#5 8#5 17#5, .umulh 8#5 8#5 17#5, .adds 12#5 12#5 14#5, .mul 14#5 9#5 17#5,
  .umulh 9#5 9#5 17#5, .adcs 14#5 14#5 8#5, .mul 10#5 10#5 17#5, .adc 10#5 10#5 9#5, .adds 13#5 13#5 14#5,
  .adcz 14#5 10#5, .andi 10#5 13#5 0x0000000000000003#64, .andi 8#5 13#5 0xfffffffffffffffc#64,
  .extr 13#5 14#5 13#5 2, .adds 8#5 8#5 11#5, .ubfm 11#5 14#5 2 63, .adc 9#5 14#5 11#5, .adds 8#5 8#5 13#5,
  .adcs 9#5 9#5 12#5, .adcz 10#5 10#5]

theorem PB_ok : PB.all Op.evOk = true := by decide

/-- The multiply-reduce part, from the sum `A` and `r`. -/
theorem pb_mr (g : G) :
    MR (add3 (g.r 8#5) (g.r 11#5) 0)
      (add3 (g.r 9#5) (g.r 12#5) (((g.r 8#5).toNat + (g.r 11#5).toNat + 0) / 2 ^ 64))
      (add3 (g.r 10#5) (g.r 15#5)
        (((g.r 9#5).toNat + (g.r 12#5).toNat + ((g.r 8#5).toNat + (g.r 11#5).toNat + 0) / 2 ^ 64) / 2 ^ 64))
      (g.r 16#5) (g.r 17#5) ((run PB g).r 8#5) ((run PB g).r 9#5) ((run PB g).r 10#5) := by
  simp only [run, PB, List.foldl, Op.ev, G.wr_r, G.wr_v, G.wr_ps, G.wf_r, G.wf_ps, G.wf_v,
    awc_fst, awc_c, umulh_eq, ubfm_lsr2, extr2, Bool.toNat_false]
  simp (config := { decide := true }) only [if_true, if_false, awc_fst, awc_c, Bool.toNat_false]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `PB` on values: `h ↦ (h + m + 2^128) r`, bounded. -/
theorem pb_spec (g : G) (h15 : g.r 15#5 = 1#64)
    (hb : val3 (g.r 8#5) (g.r 9#5) (g.r 10#5) < 2 ^ 130 + 2 ^ 128)
    (hr0 : (g.r 16#5).toNat < 2 ^ 60) (hr1 : (g.r 17#5).toNat < 2 ^ 60) :
    val3 ((run PB g).r 8#5) ((run PB g).r 9#5) ((run PB g).r 10#5) % p1305 =
      (val3 (g.r 8#5) (g.r 9#5) (g.r 10#5) + ((g.r 11#5).toNat + 2 ^ 64 * (g.r 12#5).toNat) + 2 ^ 128) *
        ((g.r 16#5).toNat + 2 ^ 64 * (g.r 17#5).toNat) % p1305 ∧
    val3 ((run PB g).r 8#5) ((run PB g).r 9#5) ((run PB g).r 10#5) < 2 ^ 130 + 2 ^ 128 := by
  have m := pb_mr g
  rw [h15] at m
  generalize g.r 8#5 = h0, g.r 9#5 = h1, g.r 10#5 = h2, g.r 11#5 = m0, g.r 12#5 = m1 at m hb ⊢
  have t1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have b0 := h0.isLt; have b1 := h1.isLt; have b2 := h2.isLt; have bm0 := m0.isLt; have bm1 := m1.isLt
  unfold val3 at hb
  have h2s : h2.toNat ≤ 4 := by omega
  have e0 := toNat_add3 h0 m0 0
  have e1 := toNat_add3 h1 m1 ((h0.toNat + m0.toNat + 0) / 2 ^ 64)
  have e2 := toNat_add3 h2 1#64 ((h1.toNat + m1.toNat + (h0.toNat + m0.toNat + 0) / 2 ^ 64) / 2 ^ 64)
  rw [t1] at e2
  have hA2 : (add3 h2 1#64 ((h1.toNat + m1.toNat + (h0.toNat + m0.toNat + 0) / 2 ^ 64) / 2 ^ 64)).toNat < 8 := by
    rw [e2]; omega
  obtain ⟨k1, -, k3⟩ := MR_spec _ _ _ _ _ _ _ _ hA2 hr0 hr1 m
  refine ⟨?_, k3⟩
  rw [k1]
  congr 2
  unfold val3
  rw [e0, e1, e2]
  omega

end Q794O

namespace Q794O

/-- The final reduction modulo `2^130 - 5` and the addition of `s`. -/
def FR : List Op := [.neg 12#5 15#5, .orrz 13#5 0x0000000000000003#64, .addsi 11#5 8#5 5#12,
  .sbcs 12#5 9#5 12#5, .sbcs 13#5 10#5 13#5, .csel 8#5 11#5 8#5 .CS, .csel 9#5 12#5 9#5 .CS,
  .csel 10#5 13#5 10#5 .CS, .umov0 11#5 27#5, .umov1 12#5 27#5, .adds 8#5 8#5 11#5, .adcs 9#5 9#5 12#5,
  .adc 10#5 10#5 15#5]

theorem FR_ok : FR.all Op.evOk = true := by decide

theorem lane0_toNat (v : BitVec 128) : ((getSimdLane v 64 0).truncate 64).toNat = v.toNat % 2 ^ 64 := by
  have m : ((1#128 <<< 64) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [getSimdLane, m, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mul, Nat.shiftRight_zero]
  rw [show (2 ^ 64 - 1) % 2 ^ 128 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := v.isLt
  omega

theorem lane1_toNat (v : BitVec 128) : ((getSimdLane v 64 1).truncate 64).toNat = v.toNat / 2 ^ 64 := by
  have m : ((1#128 <<< 64) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [getSimdLane, m, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.one_mul, Nat.shiftRight_eq_div_pow]
  rw [show (2 ^ 64 - 1) % 2 ^ 128 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := v.isLt
  omega

theorem fr_spec (g : G) (h15 : g.r 15#5 = 1#64)
    (hb : val3 (g.r 8#5) (g.r 9#5) (g.r 10#5) < 2 ^ 130 + 2 ^ 128) :
    ((run FR g).r 8#5).toNat + 2 ^ 64 * ((run FR g).r 9#5).toNat =
      (val3 (g.r 8#5) (g.r 9#5) (g.r 10#5) % p1305 + (g.v 27#5).toNat) % 2 ^ 128 := by
  simp only [run, FR, List.foldl, Op.ev, G.wr_r, G.wr_v, G.wr_ps, G.wf_r, G.wf_ps, G.wf_v]
  simp (config := { decide := true }) only [if_true, if_false, h15, ConditionHolds]
  simp only [awc_fst, toNat_add3, awc_c, lane0_toNat, lane1_toNat]
  have c0 : ~~~add3 (0#64) (~~~1#64) true.toNat = 0#64 := by decide
  have c5 : (BitVec.zeroExtend 64 5#12 : BitVec 64) = 5#64 := by decide
  rw [c0, c5]
  have e1 := awc_c (g.r 8#5) 5#64 false
  generalize (AddWithCarry64 (g.r 8#5) 5#64 false).2.c = c1 at e1 ⊢
  have e2 := awc_c (g.r 9#5) 0#64 c1
  generalize (AddWithCarry64 (g.r 9#5) 0#64 c1).2.c = c2 at e2 ⊢
  have e3 := awc_c (g.r 10#5) (~~~3#64) c2
  generalize (AddWithCarry64 (g.r 10#5) (~~~3#64) c2).2.c = c3 at e3 ⊢
  have n3 : (~~~3#64 : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
  have n5 : (5#64 : BitVec 64).toNat = 5 := rfl
  have n0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [n3] at e3
  rw [n5] at e1
  rw [n0] at e2
  unfold val3 at hb ⊢
  have b0 := (g.r 8#5).isLt; have b1 := (g.r 9#5).isLt; have b2 := (g.r 10#5).isLt
  have bv := (g.v 27#5).isLt
  generalize (g.r 8#5) = h0, (g.r 9#5) = h1, (g.r 10#5) = h2, (g.v 27#5) = sv at *
  have key : ∀ H : Nat, H < 2 ^ 130 + 2 ^ 128 → H % p1305 = if H < p1305 then H else H - p1305 := by
    intro H hH
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by unfold p1305 at *; omega)]
  rw [key _ hb]
  cases c1 <;> cases c2 <;> cases c3 <;>
    simp only [Bool.toNat_false, Bool.toNat_true, if_true, if_false, Bool.false_eq_true, toNat_add3,
      n5, n0] at e1 e2 e3 ⊢ <;> split <;> unfold p1305 at * <;> omega

end Q794O
end

section
/-!
# q772 Poly1305: the block loop computes RFC 8439's `accumulate` (mod `2^130 - 5`)

Byte/word lemmas are copied from `Poly1305BoringsslV2.Bytes` (an older semantics).
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

theorem leBytesToNum_append_one (bs : List (BitVec 8)) : leBytesToNum (bs ++ [1#8]) = leBytesToNum bs + 256 ^ bs.length := by
  induction bs with
  | nil => simp [leBytesToNum]
  | cons b bs ih =>
    simp only [leBytesToNum, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]; ring

/-! ## RFC 8439's loop -/

theorem accumulate_short (R a : Nat) (L : List (BitVec 8)) (h0 : 0 < L.length) (h : L.length ≤ 16) :
    accumulate R a L = R * (a + leBytesToNum (L ++ [1#8])) % p1305 := by
  have : (L.length + 15) / 16 = 1 := by omega
  simp [accumulate, this, List.take_of_length_le h]

theorem accumulate_long (R a : Nat) (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    accumulate R a L = accumulate R (R * (a + leBytesToNum (L.take 16 ++ [1#8])) % p1305) (L.drop 16) := by
  have e : (L.length + 15) / 16 = ((L.drop 16).length + 15) / 16 + 1 := by simp; omega
  unfold accumulate
  rw [e, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  congr 1
  funext x y
  rw [List.drop_drop]
  rw [show 16 * y.succ = 16 + 16 * y by omega]

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n → accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [accumulate_long R a (m1 ++ m2) (by simp; omega), accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ _ _ (by simp; omega)

end Q772.Poly
end

section
/-!
# q794 open kernel: the hash state and RFC 8439's `accumulate`

`HS A h0 h1 h2`: the limbs hold a representative of `A` modulo `2^130 - 5`, small enough for the
next block. `pb_acc`: the Poly1305 block turns `HS A` into `HS (accumulate R A blk)`.
-/

open Arm64 ChachaPolyCt Q772 Q772.Kern Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- The hash state: the limbs represent `A` modulo `p`, bounded. -/
def HS (A : Nat) (h0 h1 h2 : BitVec 64) : Prop :=
  val3 h0 h1 h2 % p1305 = A % p1305 ∧ val3 h0 h1 h2 < 2 ^ 130 + 2 ^ 128

theorem HS.zero : HS 0 0#64 0#64 0#64 := by
  have e : val3 0#64 0#64 0#64 = 0 := by simp [val3]
  exact ⟨congrArg (· % p1305) e, by rw [e]; norm_num⟩

theorem acc16 (R A : Nat) (blk : List (BitVec 8)) (hl : blk.length = 16) :
    accumulate R A blk = R * (A + leBytesToNum blk + 2 ^ 128) % p1305 := by
  rw [Poly.accumulate_short R A blk (by omega) (by omega), Poly.leBytesToNum_append_one, hl,
    show (256 : Nat) ^ 16 = 2 ^ 128 by norm_num, Nat.add_assoc]

/-- `r` as the kernel holds it: `x16 + 2^64 x17`, both limbs below `2^60`. -/
structure RK (R : Nat) (r0 r1 : BitVec 64) : Prop where
  val : r0.toNat + 2 ^ 64 * r1.toNat = R
  b0 : r0.toNat < 2 ^ 60
  b1 : r1.toNat < 2 ^ 60

/-- The Poly1305 block on the hash state. -/
theorem pb_acc (g : G) (R A : Nat) (blk : List (BitVec 8)) (hl : blk.length = 16)
    (hm : (g.r 11#5).toNat + 2 ^ 64 * (g.r 12#5).toNat = leBytesToNum blk) (h15 : g.r 15#5 = 1#64)
    (hR : RK R (g.r 16#5) (g.r 17#5)) (hH : HS A (g.r 8#5) (g.r 9#5) (g.r 10#5)) :
    HS (accumulate R A blk) ((run PB g).r 8#5) ((run PB g).r 9#5) ((run PB g).r 10#5) := by
  obtain ⟨e, b⟩ := pb_spec g h15 hH.2 hR.b0 hR.b1
  refine ⟨?_, b⟩
  rw [e, acc16 R A blk hl, Nat.mod_mod, hR.val, hm, Nat.mul_comm, Nat.mul_mod, Nat.add_assoc,
    Nat.add_mod, hH.1, ← Nat.add_mod, ← Nat.mul_mod, ← Nat.add_assoc]

/-- `umov x11, v.d[0]; umov x12, v.d[1]`. -/
theorem umov_pair (v : BitVec 128) :
    ((getSimdLane v 64 0).truncate 64).toNat + 2 ^ 64 * ((getSimdLane v 64 1).truncate 64).toNat = v.toNat := by
  rw [lane0_toNat, lane1_toNat]; omega

/-! ## Byte lists -/

theorem accumulate_blocks (R : Nat) (m : Memory) (a : BitVec 64) (A k : Nat) :
    accumulate R A (readBytes m a (16 * (k + 1))) =
      accumulate R (accumulate R A (readBytes m a (16 * k))) (readBytes m (a + BitVec.ofNat 64 (16 * k)) 16) := by
  rw [show 16 * (k + 1) = 16 * k + 16 by omega, Poly.rb_add,
    Poly.accumulate_append R k _ _ _ (by rw [Poly.len_rb])]

theorem le_readLe (m : Memory) : ∀ (n : Nat) (a : BitVec 64), leBytesToNum (readBytes m a n) = readLe m a n
  | 0, a => rfl
  | n + 1, a => by
    rw [Poly.rb_succ, readLe, ← le_readLe m n (a + 1#64)]
    rfl

theorem le_read64 (m : Memory) (a : BitVec 64) :
    (m.read64 a).toNat = leBytesToNum (readBytes m a 8) := by
  rw [le_readLe, readLe_read64]

theorem le_pair (m : Memory) (a : BitVec 64) :
    (m.read64 a).toNat + 2 ^ 64 * (m.read64 (a + 8#64)).toNat = leBytesToNum (readBytes m a 16) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, Poly.rb_add, Poly.le_append, Poly.len_rb, le_read64, le_read64]
  rfl

theorem le_read128 (m : Memory) (a : BitVec 64) :
    (m.read128 a).toNat = leBytesToNum (readBytes m a 16) := by
  rw [← le_pair]
  unfold Mem.read128
  rw [Poly.toNat_append']
  omega

/-! ## The tag bytes -/

/-- The `n` little-endian bytes of `x`. -/
def numToLe (n x : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (x / 256 ^ i)

theorem numToLe_succ (n x : Nat) :
    numToLe (n + 1) x = BitVec.ofNat 8 x :: numToLe n (x / 256) := by
  unfold numToLe
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun j _ => ?_⟩
  simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm]

theorem numToLe_le : ∀ bs : List (BitVec 8), numToLe bs.length (leBytesToNum bs) = bs
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, numToLe_succ]
    have e : leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl
    have hb := b.isLt
    rw [e, show (b.toNat + 256 * leBytesToNum bs) / 256 = leBytesToNum bs by omega, numToLe_le bs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega

theorem numTo16_le (bs : List (BitVec 8)) (h : bs.length = 16) : numTo16LeBytes (leBytesToNum bs) = bs := by
  have := numToLe_le bs
  rw [h] at this
  exact this

theorem numTo16_mod (X : Nat) : numTo16LeBytes (X % 2 ^ 128) = numTo16LeBytes X := by
  unfold numTo16LeBytes
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 16 := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e : (2 : Nat) ^ 128 = 256 ^ i * 256 ^ (16 - i) := by
    rw [← Nat.pow_add, show i + (16 - i) = 16 by omega]; norm_num
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact ⟨256 ^ (16 - i - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩

/-! ## Padding and the MAC message -/

theorem pad16_len (L : List (BitVec 8)) : (L ++ pad16 L).length = 16 * ((L.length + 15) / 16) := by
  unfold pad16
  split <;> simp <;> omega

theorem le_zeros : ∀ n, leBytesToNum (List.replicate n (0#8)) = 0
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ]
    show (0#8 : BitVec 8).toNat + 256 * leBytesToNum (List.replicate n (0#8)) = 0
    rw [le_zeros n]; rfl

/-- The padded message from memory: full blocks, then the last partial block. -/
theorem acc_pad (R A : Nat) (m : Memory) (a : BitVec 64) (q t : Nat) (ht : t < 16) :
    accumulate R A (readBytes m a (16 * q + t) ++ pad16 (readBytes m a (16 * q + t))) =
      if t = 0 then accumulate R A (readBytes m a (16 * q))
      else R * (accumulate R A (readBytes m a (16 * q)) +
        leBytesToNum (readBytes m (a + BitVec.ofNat 64 (16 * q)) t) + 2 ^ 128) % p1305 := by
  have hl : (readBytes m a (16 * q + t)).length = 16 * q + t := Poly.len_rb _ _ _
  split
  · subst_vars
    unfold pad16
    rw [hl, if_pos (by omega), List.append_nil, Nat.add_zero]
  · unfold pad16
    rw [hl, if_neg (by omega), Poly.rb_add, List.append_assoc,
      Poly.accumulate_append R q _ _ _ (Poly.len_rb _ _ _),
      acc16 _ _ _ (by simp [Poly.len_rb]; omega), Poly.le_append, le_zeros, Nat.mul_zero, Nat.add_zero]

theorem le_num8 (x : Nat) : leBytesToNum (numTo8LeBytes x) = x % 2 ^ 64 := by
  have e : numTo8LeBytes x = numToLe 8 x := rfl
  rw [e]
  simp only [numToLe_succ, show (8 : Nat) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [numToLe, List.range_zero, List.map_nil, leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.toNat_ofNat, Nat.div_div_eq_div_mul]
  omega

/-- The MAC message in three parts. -/
theorem acc_mac (R : Nat) (aad ct : List (BitVec 8)) :
    accumulate R 0 (macData aad ct) =
      R * (accumulate R (accumulate R 0 (aad ++ pad16 aad)) (ct ++ pad16 ct) +
        (aad.length % 2 ^ 64 + 2 ^ 64 * (ct.length % 2 ^ 64)) + 2 ^ 128) % p1305 := by
  unfold macData
  simp only [List.append_assoc]
  rw [← List.append_assoc aad, Poly.accumulate_append R _ _ _ _ (pad16_len aad),
    ← List.append_assoc ct, Poly.accumulate_append R _ _ _ _ (pad16_len ct),
    acc16 _ _ _ (by simp [numTo8LeBytes]), Poly.le_append, le_num8, le_num8]
  simp [numTo8LeBytes]

end Q794O
end

section
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q783.ChN
end

section
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

/-! ## Memory written -/

end Q772
end

section
/-!
# q772: the two entry states, and C strings
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## C strings -/

/-! ## Byte values in registers -/

end Q772
end

section
/-!
# q772: register and control-flow instructions on explicit states
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

end Q772
end

section
/-!
# q772: musl's `strcmp`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

end Q772
end

section
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

end Q772
end

section
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

/-- Two words as a doubleword, `a` in the low half. -/
def pk (a b : BitVec 32) : BitVec 64 := b ++ a

theorem toNat_pk (a b : BitVec 32) : (pk a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  unfold pk
  rw [toNat_append']
  omega

theorem read64_pk (m : Memory) (a : BitVec 64) : m.read64 a = pk (m.read32 a) (m.read32 (a + 4#64)) := by
  unfold Mem.read64 Mem.read32 pk
  simp only [BitVec.add_zero]
  rw [show a + 4#64 + 1#64 = a + 5#64 by rw [BitVec.add_assoc]; rfl,
    show a + 4#64 + 2#64 = a + 6#64 by rw [BitVec.add_assoc]; rfl,
    show a + 4#64 + 3#64 = a + 7#64 by rw [BitVec.add_assoc]; rfl]
  generalize m.read8 a = b0
  generalize m.read8 (a + 1#64) = b1
  generalize m.read8 (a + 2#64) = b2
  generalize m.read8 (a + 3#64) = b3
  generalize m.read8 (a + 4#64) = b4
  generalize m.read8 (a + 5#64) = b5
  generalize m.read8 (a + 6#64) = b6
  generalize m.read8 (a + 7#64) = b7
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | omega
    | congr 1; omega

/-! ## The encryption, one block at a time -/

end Q783.ChN
end

section
/-!
# q794 open kernel: the ChaCha20 block that yields the Poly1305 key
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- The `ROL8` byte table: `tbl` with it rotates each 32-bit lane left by 8. -/
def rol8V : BitVec 128 := 0x0e0d0c0f0a09080b0605040702010003#128

theorem tbl_rol8 (vr : BitVec 5 → BitVec 128) (n m : BitVec 5) (h : vr m = rol8V) :
    tblF vr n m = Q794N.vrot (vr n) 8 := by
  unfold tblF
  simp [h, rol8V, Id.run, List.range', List.foldl]
  generalize vr n = x
  rw [show ∀ y : BitVec 128, (pure y : Id (BitVec 128)) = y from fun _ => rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Q794N.vrot, Q794N.P4, Q794N.ln, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateLeft, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-! ## The kernel's double round on one thread -/

/-- A column (or diagonal) round of one thread, in the kernel's register order (`t` a temporary,
`r` the `ROL8` table). -/
def khalf (a b c d t r : BitVec 5) : List Op :=
  [.vadd a a b, .veor d d a, .rev32 d d, .vadd c c d, .veor b b c, .ushr20 t b, .sli12 t b,
   .vadd a a t, .veor d d a, .tbl d d r, .vadd c c d, .veor t t c, .ushr25 b t, .sli7 b t]

def kdr (a b c d t r : BitVec 5) : List Op :=
  khalf a b c d t r ++ [.ext b b b 4#4, .ext c c c 8#4, .ext d d d 12#4] ++ khalf a b c d t r ++
    [.ext b b b 12#4, .ext c c c 8#4, .ext d d d 4#4]

/-- Six distinct registers. -/
structure Dist6 (a b c d t r : BitVec 5) : Prop where
  d5 : Q794N.Dist a b c d t
  ar : a ≠ r
  br : b ≠ r
  cr : c ≠ r
  dr : d ≠ r
  tr : t ≠ r

section
variable {a b c d t r : BitVec 5} (h : Dist6 a b c d t r) (g : G) (hr : g.v r = rol8V)
include h hr

theorem khalf_a : (run (khalf a b c d t r) g).v a = Q794N.qA (g.v a) (g.v b) (g.v c) (g.v d) := by
  have := h.d5.ab; have := h.d5.ac; have := h.d5.ad; have := h.d5.a_t; have := h.d5.bc; have := h.d5.bd
  have := h.d5.bt; have := h.d5.cd; have := h.d5.ct; have := h.d5.dt
  have := h.ar; have := h.br; have := h.cr; have := h.dr; have := h.tr
  apply Q794N.P4_ext <;>
  simp [run, khalf, Op.ev, Ne.symm, *, tbl_rol8, Q794N.qA, Q794N.qrl, quarterRound, Q794N.ln_vadd,
    Q794N.ln_xor, Q794N.ln_vrot, Q794N.ln_vshr, Q794N.ln_vsli, Q794N.sli12, Q794N.sli7]

theorem khalf_b : (run (khalf a b c d t r) g).v b = Q794N.qB (g.v a) (g.v b) (g.v c) (g.v d) := by
  have := h.d5.ab; have := h.d5.ac; have := h.d5.ad; have := h.d5.a_t; have := h.d5.bc; have := h.d5.bd
  have := h.d5.bt; have := h.d5.cd; have := h.d5.ct; have := h.d5.dt
  have := h.ar; have := h.br; have := h.cr; have := h.dr; have := h.tr
  apply Q794N.P4_ext <;>
  simp [run, khalf, Op.ev, Ne.symm, *, tbl_rol8, Q794N.qB, Q794N.qrl, quarterRound, Q794N.ln_vadd,
    Q794N.ln_xor, Q794N.ln_vrot, Q794N.ln_vshr, Q794N.ln_vsli, Q794N.sli12, Q794N.sli7]

theorem khalf_c : (run (khalf a b c d t r) g).v c = Q794N.qC (g.v a) (g.v b) (g.v c) (g.v d) := by
  have := h.d5.ab; have := h.d5.ac; have := h.d5.ad; have := h.d5.a_t; have := h.d5.bc; have := h.d5.bd
  have := h.d5.bt; have := h.d5.cd; have := h.d5.ct; have := h.d5.dt
  have := h.ar; have := h.br; have := h.cr; have := h.dr; have := h.tr
  apply Q794N.P4_ext <;>
  simp [run, khalf, Op.ev, Ne.symm, *, tbl_rol8, Q794N.qC, Q794N.qrl, quarterRound, Q794N.ln_vadd,
    Q794N.ln_xor, Q794N.ln_vrot, Q794N.ln_vshr, Q794N.ln_vsli, Q794N.sli12, Q794N.sli7]

theorem khalf_d : (run (khalf a b c d t r) g).v d = Q794N.qD (g.v a) (g.v b) (g.v c) (g.v d) := by
  have := h.d5.ab; have := h.d5.ac; have := h.d5.ad; have := h.d5.a_t; have := h.d5.bc; have := h.d5.bd
  have := h.d5.bt; have := h.d5.cd; have := h.d5.ct; have := h.d5.dt
  have := h.ar; have := h.br; have := h.cr; have := h.dr; have := h.tr
  apply Q794N.P4_ext <;>
  simp [run, khalf, Op.ev, Ne.symm, *, tbl_rol8, Q794N.qD, Q794N.qrl, quarterRound, Q794N.ln_vadd,
    Q794N.ln_xor, Q794N.ln_vrot, Q794N.ln_vshr, Q794N.ln_vsli, Q794N.sli12, Q794N.sli7]


end


theorem kexts {a b c d t r : BitVec 5} (h : Dist6 a b c d t r) (x y z : BitVec 4) (g : G) :
    (run [.ext b b b x, .ext c c c y, .ext d d d z] g).v a = g.v a ∧
    (run [.ext b b b x, .ext c c c y, .ext d d d z] g).v b = ((g.v b ++ g.v b) >>> (x.toNat * 8)).truncate 128 ∧
    (run [.ext b b b x, .ext c c c y, .ext d d d z] g).v c = ((g.v c ++ g.v c) >>> (y.toNat * 8)).truncate 128 ∧
    (run [.ext b b b x, .ext c c c y, .ext d d d z] g).v d = ((g.v d ++ g.v d) >>> (z.toNat * 8)).truncate 128 := by
  have := h.d5.ab; have := h.d5.ac; have := h.d5.ad; have := h.d5.bc; have := h.d5.bd; have := h.d5.cd
  simp [run, Op.ev, Ne.symm, *]

theorem ext4 (x : BitVec 128) : ((x ++ x) >>> ((4#4 : BitVec 4).toNat * 8)).truncate 128 = Q794N.vext x 1 :=
  Q794N.ext1 x
theorem ext8 (x : BitVec 128) : ((x ++ x) >>> ((8#4 : BitVec 4).toNat * 8)).truncate 128 = Q794N.vext x 2 :=
  Q794N.ext2 x
theorem ext12 (x : BitVec 128) : ((x ++ x) >>> ((12#4 : BitVec 4).toNat * 8)).truncate 128 = Q794N.vext x 3 :=
  Q794N.ext3 x

theorem khalf_r (a b c d t r : BitVec 5) (h : Dist6 a b c d t r) (g : G) :
    (run (khalf a b c d t r) g).v r = g.v r := by
  have := h.ar; have := h.br; have := h.cr; have := h.dr; have := h.tr
  simp [run, khalf, Op.ev, Ne.symm, *]

theorem kexts_r (a b c d t r : BitVec 5) (h : Dist6 a b c d t r) (x y z : BitVec 4) (g : G) :
    (run [.ext b b b x, .ext c c c y, .ext d d d z] g).v r = g.v r := by
  have := h.br; have := h.cr; have := h.dr
  simp [run, Op.ev, Ne.symm, *]

/-- The kernel's double round on one thread is RFC 8439's `inner_block` on its rows. -/
theorem kdr_eval {a b c d t r : BitVec 5} (h : Dist6 a b c d t r) (g : G) (hr : g.v r = rol8V) :
    (run (kdr a b c d t r) g).v a = Q794N.drA (g.v a) (g.v b) (g.v c) (g.v d) ∧
    (run (kdr a b c d t r) g).v b = Q794N.drB (g.v a) (g.v b) (g.v c) (g.v d) ∧
    (run (kdr a b c d t r) g).v c = Q794N.drC (g.v a) (g.v b) (g.v c) (g.v d) ∧
    (run (kdr a b c d t r) g).v d = Q794N.drD (g.v a) (g.v b) (g.v c) (g.v d) ∧
    (run (kdr a b c d t r) g).v r = g.v r := by
  simp only [kdr, run_append]
  have r1 := khalf_r a b c d t r h g
  have r2 := kexts_r a b c d t r h 4#4 8#4 12#4 (run (khalf a b c d t r) g)
  have r3 := khalf_r a b c d t r h (run [.ext b b b 4#4, .ext c c c 8#4, .ext d d d 12#4] (run (khalf a b c d t r) g))
  have r4 := kexts_r a b c d t r h 12#4 8#4 4#4 (run (khalf a b c d t r)
    (run [.ext b b b 4#4, .ext c c c 8#4, .ext d d d 12#4] (run (khalf a b c d t r) g)))
  have hr2 : (run [.ext b b b 4#4, .ext c c c 8#4, .ext d d d 12#4] (run (khalf a b c d t r) g)).v r = rol8V := by
    rw [r2, r1, hr]
  obtain ⟨e1, e2, e3, e4⟩ := kexts h 12#4 8#4 4#4 (run (khalf a b c d t r)
    (run [.ext b b b 4#4, .ext c c c 8#4, .ext d d d 12#4] (run (khalf a b c d t r) g)))
  obtain ⟨f1, f2, f3, f4⟩ := kexts h 4#4 8#4 12#4 (run (khalf a b c d t r) g)
  refine ⟨?_, ?_, ?_, ?_, by rw [r4, r3, r2, r1]⟩
  · rw [e1, khalf_a h _ hr2, f1, f2, f3, f4, khalf_a h g hr, khalf_b h g hr, khalf_c h g hr, khalf_d h g hr,
      ext4, ext8, ext12]; rfl
  · rw [e2, khalf_b h _ hr2, f1, f2, f3, f4, khalf_a h g hr, khalf_b h g hr, khalf_c h g hr, khalf_d h g hr,
      ext4, ext8, ext12, ext12]; rfl
  · rw [e3, khalf_c h _ hr2, f1, f2, f3, f4, khalf_a h g hr, khalf_b h g hr, khalf_c h g hr, khalf_d h g hr,
      ext4, ext8, ext12, ext8]; rfl
  · rw [e4, khalf_d h _ hr2, f1, f2, f3, f4, khalf_a h g hr, khalf_b h g hr, khalf_c h g hr, khalf_d h g hr,
      ext4, ext8, ext12, ext4]; rfl

/-- `tblF` with the table register's value. -/
def tblG (tab idxV : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:16] do
      let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 :=
        if idx < 16 * 1 then (tab >>> ((idx % 16) * 8)) &&& 0xff#128
        else 0#128
      acc := acc ||| (b <<< (i * 8))
    return acc

theorem tblF_eq (vr : BitVec 5 → BitVec 128) (n m : BitVec 5) : tblF vr n m = tblG (vr n) (vr m) := by
  unfold tblF tblG
  simp only [Id.run]
  congr 1
  refine congrArg (forIn _ _) (funext fun i => funext fun r => ?_)
  by_cases hlt : (vr m >>> (i * 8) &&& 255#128).toNat < 16 * 1
  · rw [if_pos hlt, if_pos hlt, Nat.div_eq_of_lt (by omega)]; simp
  · rw [if_neg hlt, if_neg hlt]

/-! ## Slicing a vector block onto the registers of one thread -/

/-- Shapes that read and write vector registers only. -/
def Op.vOnly : Op → Bool
  | .vadd .. | .veor .. | .vand .. | .vorr .. | .ushr20 .. | .sli12 .. | .ushr25 .. | .sli7 ..
  | .rev32 .. | .tbl .. | .ext .. => true
  | _ => false

/-- The vector registers a vector-only shape reads. -/
def Op.vsrc : Op → List (BitVec 5)
  | .vadd _ n m | .veor _ n m | .vand _ n m | .vorr _ n m | .tbl _ n m | .ext _ n m _ => [n, m]
  | .ushr20 _ n | .ushr25 _ n | .rev32 _ n => [n]
  | .sli12 d n | .sli7 d n => [d, n]
  | _ => []

theorem ev_v_other (o : Op) (g : G) (j : BitVec 5) (hj : j ∉ o.vdst) : (o.ev g).v j = g.v j := by
  cases o <;> simp_all [Op.ev, Op.vdst]

theorem ev_v_dep (o : Op) (ho : o.vOnly = true) (g g' : G) (hs : ∀ j ∈ o.vsrc, g.v j = g'.v j) :
    ∀ j ∈ o.vdst, (o.ev g).v j = (o.ev g').v j := by
  cases o <;> simp only [Op.vOnly, Bool.false_eq_true] at ho <;>
    simp only [Op.vdst, List.mem_singleton, forall_eq, Op.ev, G.wv_v, if_true] <;>
    simp only [Op.vsrc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs <;>
    simp only [hs, tblF_eq]

/-- Backward slice: the ops whose results reach the registers `L`, and the registers they need. -/
def slice : List Op → List (BitVec 5) → List Op × List (BitVec 5)
  | [], L => ([], L)
  | o :: os, L =>
    let p := slice os L
    if o.vdst.any (fun j => decide (j ∈ p.2)) then (o :: p.1, o.vsrc ++ p.2.filter (fun j => decide (j ∉ o.vdst)))
    else p

theorem slice_ok : ∀ (l : List Op), l.all Op.vOnly = true → ∀ (L : List (BitVec 5)) (g g' : G),
    (∀ j ∈ (slice l L).2, g.v j = g'.v j) → ∀ j ∈ L, (run l g).v j = (run (slice l L).1 g').v j
  | [], _, L, g, g', hg, j, hj => hg j hj
  | o :: os, hv, L, g, g', hg, j, hj => by
    rw [List.all_cons, Bool.and_eq_true] at hv
    simp only [slice] at hg ⊢
    by_cases hk : (o.vdst.any fun j => decide (j ∈ (slice os L).2)) = true
    · rw [if_pos hk] at hg ⊢
      rw [run_cons, run_cons]
      refine slice_ok os hv.2 L _ _ (fun i hi => ?_) j hj
      by_cases hd : i ∈ o.vdst
      · exact ev_v_dep o hv.1 g g' (fun s hs => hg s (by simp [hs])) i hd
      · rw [ev_v_other o g i hd, ev_v_other o g' i hd]
        exact hg i (by simp [hi, hd])
    · rw [if_neg hk] at hg ⊢
      rw [run_cons]
      refine slice_ok os hv.2 L _ _ (fun i hi => ?_) j hj
      have hd : i ∉ o.vdst := fun h' => hk (List.any_eq_true.mpr ⟨i, h', by simpa using hi⟩)
      rw [ev_v_other o g i hd]
      exact hg i hi

deriving instance DecidableEq for Op

theorem p6c20_kdr : p6c20 = kdr 0#5 5#5 10#5 15#5 20#5 26#5 := by decide
theorem p7b3c_slice : (slice p7b3c [2#5, 7#5, 12#5, 17#5]).1 = kdr 2#5 7#5 12#5 17#5 6#5 26#5 := by decide

/-! ## Block 0 and the Poly1305 key -/

abbrev V4 := BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128

def DR (x : V4) : V4 :=
  (Q794N.drA x.1 x.2.1 x.2.2.1 x.2.2.2, Q794N.drB x.1 x.2.1 x.2.2.1 x.2.2.2,
    Q794N.drC x.1 x.2.1 x.2.2.1 x.2.2.2, Q794N.drD x.1 x.2.1 x.2.2.1 x.2.2.2)

def rows4 (x : V4) : List (BitVec 32) := Q794N.rows x.1 x.2.1 x.2.2.1 x.2.2.2

theorem rows4_iter : ∀ (k : Nat) (x : V4), rows4 (DR^[k] x) = Q772.iter k (rows4 x)
  | 0, x => by simp [Q772.iter]
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Q772.iter_succ, ← rows4_iter k x]
    exact Q794N.dr_rows _ _ _ _

/-- The four little-endian bytes of each word of a row. -/
def ser4 (X : BitVec 128) : List (BitVec 8) :=
  serialize [Q794N.ln X 0, Q794N.ln X 1, Q794N.ln X 2, Q794N.ln X 3]

theorem ser4_len (X : BitVec 128) : (ser4 X).length = 16 := by simp [ser4, serialize]

theorem serialize_rows (X Y Z W : BitVec 128) :
    serialize (Q794N.rows X Y Z W) = ser4 X ++ ser4 Y ++ ser4 Z ++ ser4 W := by
  simp [serialize, Q794N.rows, ser4]

theorem le_ser4 (X : BitVec 128) : leBytesToNum (ser4 X) = X.toNat := by
  have e : ∀ w : BitVec 32, leBytesToNum ((List.range 4).map fun i => w.extractLsb' (8 * i) 8) = w.toNat := by
    intro w
    simp only [List.range, List.range.loop, List.map, leBytesToNum, List.foldr]
    simp only [BitVec.extractLsb'_toNat]
    have := w.isLt
    omega
  have h4 : ser4 X = ((List.range 4).map fun i => (Q794N.ln X 0).extractLsb' (8 * i) 8) ++
      ((List.range 4).map fun i => (Q794N.ln X 1).extractLsb' (8 * i) 8) ++
      ((List.range 4).map fun i => (Q794N.ln X 2).extractLsb' (8 * i) 8) ++
      ((List.range 4).map fun i => (Q794N.ln X 3).extractLsb' (8 * i) 8) := by
    simp [ser4, serialize]
  rw [h4, Poly.le_append, Poly.le_append, Poly.le_append, e, e, e, e]
  simp only [List.length_append, List.length_map, List.length_range]
  rw [← Q794N.P4_eta X, Q794N.toNat_P4]
  simp only [Q794N.P4_eta]
  omega

theorem rows_vadd (A B C D A' B' C' D' : BitVec 128) :
    Q794N.rows (Q794N.vadd A A') (Q794N.vadd B B') (Q794N.vadd C C') (Q794N.vadd D D') =
      List.zipWith (· + ·) (Q794N.rows A B C D) (Q794N.rows A' B' C' D') := by
  simp [Q794N.rows, Q794N.ln_vadd]

/-- The Poly1305 key from the block-0 rows after ten double rounds. -/
theorem keygen_rows (x : V4) (key nonce : List (BitVec 8)) (h0 : rows4 x = initState key 0#32 nonce) :
    leBytesToNum ((poly1305KeyGen key nonce).take 16) = (Q794N.vadd (DR^[10] x).1 x.1).toNat ∧
    leBytesToNum (((poly1305KeyGen key nonce).drop 16).take 16) = (Q794N.vadd (DR^[10] x).2.1 x.2.1).toNat := by
  have hb : chacha20Block key 0#32 nonce = serialize (Q794N.rows (Q794N.vadd (DR^[10] x).1 x.1)
      (Q794N.vadd (DR^[10] x).2.1 x.2.1) (Q794N.vadd (DR^[10] x).2.2.1 x.2.2.1)
      (Q794N.vadd (DR^[10] x).2.2.2 x.2.2.2)) := by
    rw [rows_vadd]
    have := rows4_iter 10 x
    unfold rows4 at this h0
    rw [this, h0]
    rfl
  unfold poly1305KeyGen
  rw [hb, serialize_rows]
  simp only [List.append_assoc]
  constructor
  · rw [List.take_take, show min 16 32 = 16 from rfl, List.take_append_of_le_length (by rw [ser4_len]),
      List.take_of_length_le (by rw [ser4_len]), le_ser4]
  · have g : ∀ (P Q R : List (BitVec 8)), P.length = 16 → Q.length = 16 →
        ((List.take 32 (P ++ (Q ++ R))).drop 16).take 16 = Q := by
      intro P Q R hP hQ
      simp [List.take_append, List.drop_append, hP, hQ]
      exact List.take_of_length_le (by omega)
    rw [g _ _ _ (ser4_len _) (ser4_len _), le_ser4]

def constsV : BitVec 128 := Q794N.P4 0x61707865#32 0x3320646e#32 0x79622d32#32 0x6b206574#32
def clampV : BitVec 128 := 0x0ffffffc0ffffffc0ffffffc0fffffff#128

theorem rd128_P4 (m : Memory) (a : BitVec 64) : m.read128 a =
    Q794N.P4 (m.read32 a) (m.read32 (a + 4#64)) (m.read32 (a + 8#64)) (m.read32 (a + 8#64 + 4#64)) := by
  apply BitVec.eq_of_toNat_eq
  unfold Mem.read128
  rw [Poly.toNat_append', Q783.ChN.read64_pk m (a + 8#64), Q783.ChN.read64_pk m a, Q783.ChN.toNat_pk, Q783.ChN.toNat_pk,
    Q794N.toNat_P4]
  omega

theorem read32_readLe (m : Memory) (a : BitVec 64) : (m.read32 a).toNat = readLe m a 4 := by
  rw [← le_readLe, Poly.le_rb4]

theorem ofs (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The initial block-0 rows from the 48 bytes at `data` (key, zero counter, nonce). -/
theorem rows_init (m : Memory) (d : BitVec 64) (h0 : readLe m (d + 32#64) 4 = 0) :
    rows4 (constsV, m.read128 d, m.read128 (d + 16#64), m.read128 (d + 32#64)) =
      initState (readBytes m d 32) 0#32 (readBytes m (d + 36#64) 12) := by
  have z : m.read32 (d + 32#64) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; rw [read32_readLe, h0]; rfl
  have kw : ∀ i, i < 8 → leWord (readBytes m d 32) i = m.read32 (d + BitVec.ofNat 64 (4 * i)) :=
    fun i hi => Q772.leWord_rb m d 32 i (by omega)
  have nw : ∀ i, i < 3 → leWord (readBytes m (d + 36#64) 12) i = m.read32 (d + BitVec.ofNat 64 (36 + 4 * i)) :=
    fun i hi => by
      rw [Q772.leWord_rb m _ 12 i (by omega), show (36#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl, ofs]
  simp only [rows4, rd128_P4, initState, leWords, constsV, Q794N.rows, Q794N.ln_P4_0, Q794N.ln_P4_1,
    Q794N.ln_P4_2, Q794N.ln_P4_3, List.range, List.range.loop, List.map, constants,
    kw 0 (by omega), kw 1 (by omega), kw 2 (by omega), kw 3 (by omega), kw 4 (by omega), kw 5 (by omega),
    kw 6 (by omega), kw 7 (by omega), nw 0 (by omega), nw 1 (by omega), nw 2 (by omega)]
  have e : ∀ x y : Nat, (BitVec.ofNat 64 x : BitVec 64) = BitVec.ofNat 64 y → m.read32 (d + BitVec.ofNat 64 x) = m.read32 (d + BitVec.ofNat 64 y) :=
    fun x y h => by rw [h]
  simp only [BitVec.add_assoc, z, List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem clamp_and (X : BitVec 128) : (X &&& clampV).toNat = clamp X.toNat := by
  rw [BitVec.toNat_and]; rfl

/-- `and v, v, CLAMP; umov x16, v.d[0]; umov x17, v.d[1]` gives `r` in the kernel's form. -/
theorem rk_of (X : BitVec 128) :
    RK (clamp X.toNat) ((getSimdLane (X &&& clampV) 64 0).truncate 64)
      ((getSimdLane (X &&& clampV) 64 1).truncate 64) := by
  refine ⟨by rw [umov_pair, clamp_and], ?_, ?_⟩
  · rw [lane0_toNat, BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  · rw [lane1_toNat, BitVec.toNat_and, Nat.and_div_two_pow]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end Q794O
end

section
/-!
# q794 open kernel: the rodata vectors at `0x1000400`

`CONSTS`, `INC`, `ROL8`, `CLAMP`, as the entry memory of a loaded image holds them.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q794O

/-- The 64 rodata bytes from `0x1000400`. -/
theorem rod64 (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 64) :
    s.mem.read8 (0x1000400#64 + BitVec.ofNat 64 i) = scriptElfAt (0x400 + i) ∧
      IsReadable s.mem (0x1000400#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x400 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x400 + i)
      = 0x1000400#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at this
  have rp : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  refine ⟨?_, ⟨_, this.1, rp⟩, this.2.1⟩
  rw [this.2.2, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add]

/-- The rodata bytes are not read-write. -/
theorem rod_notRw (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 64) :
    ¬ IsRw s.mem (0x1000400#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x400 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x400 + i)
      = 0x1000400#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at this
  have rp : (scriptImg.segments[0]'(by decide +kernel)).perm ≠ Perm.rw := by decide +kernel
  intro hrw
  rw [hrw.1] at this
  exact rp (Option.some.inj this.1).symm

def rodBytes (k : Nat) : List (BitVec 8) := (List.range 16).map fun j => scriptElfAt (0x400 + 16 * k + j)

theorem rod_rb (s : State) (h : ImageLoaded s) (k : Nat) (hk : k < 4) :
    readBytes s.mem (0x1000400#64 + BitVec.ofNat 64 (16 * k)) 16 = rodBytes k := by
  unfold readBytes rodBytes
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  rw [ofs, (rod64 s h (16 * k + j) (by omega)).1, Nat.add_assoc]

theorem rod_val : leBytesToNum (rodBytes 0) = constsV.toNat ∧ leBytesToNum (rodBytes 2) = rol8V.toNat ∧
    leBytesToNum (rodBytes 3) = clampV.toNat := by
  decide +kernel

/-- A 16-byte rodata vector from its bytes. -/
theorem rod_v (s : State) (h : ImageLoaded s) (k : Nat) (hk : k < 4) (V : BitVec 128)
    (hv : leBytesToNum (rodBytes k) = V.toNat) :
    s.mem.read128 (0x1000400#64 + BitVec.ofNat 64 (16 * k)) = V := by
  apply BitVec.eq_of_toNat_eq
  rw [le_read128, rod_rb s h k hk, hv]

end Q794O
end

section
/-!
# q794 open kernel: the functional state each run carries

`Hx C b s`: `x15 = 1`, `r` in `x16`/`x17`, `s` in `v27`, the lengths in `v31`, as RFC 8439's key
(block 0 under the run's key and nonce) gives them. `HS A`: the accumulator. `Fresh C b w s`: the
input from byte `w` on is as on entry (the in-place case stores behind the hash).
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

def key (C : Ctx) (b : Bool) : List (BitVec 8) := readBytes (C.E b).mem C.P.data 32
def nonce (C : Ctx) (b : Bool) : List (BitVec 8) := readBytes (C.E b).mem (C.P.data + 36#64) 12
def KG (C : Ctx) (b : Bool) : List (BitVec 8) := poly1305KeyGen (key C b) (nonce C b)
def RR (C : Ctx) (b : Bool) : Nat := clamp (leBytesToNum ((KG C b).take 16))
def SS (C : Ctx) (b : Bool) : Nat := leBytesToNum (((KG C b).drop 16).take 16)
def aad (C : Ctx) (b : Bool) : List (BitVec 8) := readBytes (C.E b).mem C.P.ad C.P.adLen
def A0 (C : Ctx) (b : Bool) : Nat := accumulate (RR C b) 0 (aad C b ++ pad16 (aad C b))
/-- The accumulator after the AD and `q` full ciphertext blocks. -/
def Acc (C : Ctx) (b : Bool) (q : Nat) : Nat :=
  accumulate (RR C b) (A0 C b) (readBytes (C.E b).mem C.P.inp (16 * q))

theorem Acc_zero (C : Ctx) (b : Bool) : Acc C b 0 = A0 C b := by
  simp [Acc, readBytes, accumulate]

/-- The fixed part of the Poly1305 state. -/
structure Hx (C : Ctx) (b : Bool) (s : State) : Prop where
  x15 : s.regs.read 15#5 = 1#64
  rk : RK (RR C b) (s.regs.read 16#5) (s.regs.read 17#5)
  v27 : (s.vregs.read 27#5).toNat = SS C b
  v31 : (s.vregs.read 31#5).toNat = C.P.adLen + 2 ^ 64 * C.P.n

/-- The accumulator registers. -/
def HSs (A : Nat) (s : State) : Prop := HS A (s.regs.read 8#5) (s.regs.read 9#5) (s.regs.read 10#5)

def HxOk (D VD : List (BitVec 5)) : Bool :=
  !(D.contains 15#5) && !(D.contains 16#5) && !(D.contains 17#5) && !(VD.contains 27#5) &&
    !(VD.contains 31#5)

def HsOk (D : List (BitVec 5)) : Bool := !(D.contains 8#5) && !(D.contains 9#5) && !(D.contains 10#5)

theorem Hx.keep {C : Ctx} {b : Bool} {s t : State} {D VD : List (BitVec 5)} (h : Hx C b s)
    (hk : Keep D VD s t) (hok : HxOk D VD = true := by decide) : Hx C b t := by
  simp only [HxOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hok
  refine ⟨(hk.regs 15#5 a1).trans h.x15, ?_, ?_, ?_⟩
  · rw [hk.regs 16#5 a2, hk.regs 17#5 a3]; exact h.rk
  · rw [hk.vregs 27#5 a4]; exact h.v27
  · rw [hk.vregs 31#5 a5]; exact h.v31

theorem HSs.keep {A : Nat} {s t : State} {D VD : List (BitVec 5)} (h : HSs A s)
    (hk : Keep D VD s t) (hok : HsOk D = true := by decide) : HSs A t := by
  simp only [HsOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
  obtain ⟨⟨a1, a2⟩, a3⟩ := hok
  unfold HSs; rw [hk.regs 8#5 a1, hk.regs 9#5 a2, hk.regs 10#5 a3]; exact h

/-- The input from byte `w` on is as on entry. -/
def Fresh (C : Ctx) (b : Bool) (w : Nat) (m : Memory) : Prop :=
  ∀ i, w ≤ i → i < C.P.n → m.read8 (C.P.inp + BitVec.ofNat 64 i) = (C.E b).mem.read8 (C.P.inp + BitVec.ofNat 64 i)

theorem rb_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.read8 (a + BitVec.ofNat 64 i) = m'.read8 (a + BitVec.ofNat 64 i)) :
    readBytes m a n = readBytes m' a n := by
  unfold readBytes
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- Input bytes read from a fresh part. -/
theorem Fresh.rb {C : Ctx} {b : Bool} {w : Nat} {m : Memory} (h : Fresh C b w m) (x len : Nat)
    (hw : w ≤ x) (hl : x + len ≤ C.P.n) :
    readBytes m (C.P.inp + BitVec.ofNat 64 x) len = readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 x) len :=
  rb_congr fun i hi => by rw [ofs]; exact h _ (by omega) (by omega)

/-! ## One Poly1305 block on the state -/

theorem hs_pb {s t : State} (he : t = PB.foldl (fun s op => execInstPure op.instr s) s) (R A : Nat)
    (blk : List (BitVec 8)) (hl : blk.length = 16)
    (hm : (s.regs.read 11#5).toNat + 2 ^ 64 * (s.regs.read 12#5).toNat = leBytesToNum blk)
    (h15 : s.regs.read 15#5 = 1#64) (hR : RK R (s.regs.read 16#5) (s.regs.read 17#5))
    (hH : HSs A s) : HSs (accumulate R A blk) t := by
  unfold HSs
  rw [blk_r PB_ok he 8#5, blk_r PB_ok he 9#5, blk_r PB_ok he 10#5]
  exact pb_acc (G.of s) R A blk hl hm h15 hR hH

/-- `PB` on the state, with the message value `M` given. -/
theorem hs_pbv {s t : State} (he : t = PB.foldl (fun s op => execInstPure op.instr s) s) (R A M : Nat)
    (hm : (s.regs.read 11#5).toNat + 2 ^ 64 * (s.regs.read 12#5).toNat = M)
    (h15 : s.regs.read 15#5 = 1#64) (hR : RK R (s.regs.read 16#5) (s.regs.read 17#5))
    (hH : HSs A s) : HSs (R * (A + M + 2 ^ 128) % p1305) t := by
  unfold HSs
  rw [blk_r PB_ok he 8#5, blk_r PB_ok he 9#5, blk_r PB_ok he 10#5]
  obtain ⟨e, b⟩ := pb_spec (G.of s) h15 hH.2 hR.b0 hR.b1
  refine ⟨?_, b⟩
  simp only [G.of_r] at e ⊢
  rw [e, Nat.mod_mod, hR.val, hm, Nat.mul_comm, Nat.mul_mod, Nat.add_assoc,
    Nat.add_mod, hH.1, ← Nat.add_mod, ← Nat.mul_mod, ← Nat.add_assoc]

theorem umov2_r (n : BitVec 5) (g : G) (j : BitVec 5) :
    (run [Op.umov0 11#5 n, Op.umov1 12#5 n] g).r j =
      if j = 12#5 then (getSimdLane (g.v n) 64 1).truncate 64
      else if j = 11#5 then (getSimdLane (g.v n) 64 0).truncate 64 else g.r j := by
  simp only [run, List.foldl, Op.ev, G.wr_r, G.wr_v]

/-- `umov x11, vn.d[0]; umov x12, vn.d[1]` then `PB`. -/
theorem hs_upb {s t : State} (n : BitVec 5)
    (he : t = ([Op.umov0 11#5 n, Op.umov1 12#5 n] ++ PB).foldl (fun s op => execInstPure op.instr s) s) (R A : Nat)
    (h15 : s.regs.read 15#5 = 1#64) (hR : RK R (s.regs.read 16#5) (s.regs.read 17#5))
    (hH : HSs A s) : HSs (R * (A + (s.vregs.read n).toNat + 2 ^ 128) % p1305) t := by
  rw [List.foldl_append] at he
  have hu := fun j => blk_r (l := [Op.umov0 11#5 n, Op.umov1 12#5 n]) (s := s) (by simp [Op.evOk]) rfl j
  refine hs_pbv he R A _ ?_ ?_ ?_ ?_
  · rw [hu, hu, umov2_r, umov2_r]
    simp only [if_true, show (11#5 : BitVec 5) ≠ 12#5 by decide, if_false]
    exact umov_pair _
  · rw [hu, umov2_r]; simpa [G.of_r] using h15
  · rw [hu, hu, umov2_r, umov2_r]; simpa [G.of_r] using hR
  · unfold HSs at hH ⊢; rw [hu, hu, hu, umov2_r, umov2_r, umov2_r]; simpa [G.of_r] using hH

theorem blk_pure (l : List Op) (hok : l.all Op.ok = true) (s : State) :
    Pure (l.flatMap Op.dst) (l.flatMap Op.vdst) s (l.foldl (fun s op => execInstPure op.instr s) s) := by
  induction l generalizing s with
  | nil => exact Pure.refl _ _ _
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have := (op_exec op hok.1 s).1.trans (ih hok.2 (execInstPure op.instr s))
    simpa [List.flatMap_cons] using this

theorem reach_mono {k : State → State} {s₀ S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h : Reach k s₀ S Q) (hq : ∀ T, Q T → Q' T) : Reach k s₀ S Q' := fun hs => by
  obtain ⟨tr, S', a, c, d⟩ := h hs
  exact ⟨tr, S', a, c, hq _ d⟩

@[simp] theorem ev_vorr (d n m : BitVec 5) (g : G) : (Op.vorr d n m).ev g = g.wv d (g.v n ||| g.v m) := rfl
@[simp] theorem ev_vadd (d n m : BitVec 5) (g : G) : (Op.vadd d n m).ev g = g.wv d (Q794N.vadd (g.v n) (g.v m)) := rfl
@[simp] theorem ev_vand (d n m : BitVec 5) (g : G) : (Op.vand d n m).ev g = g.wv d (g.v n &&& g.v m) := rfl
@[simp] theorem ev_umov0 (d n : BitVec 5) (g : G) : (Op.umov0 d n).ev g = g.wr d ((getSimdLane (g.v n) 64 0).truncate 64) := rfl
@[simp] theorem ev_umov1 (d n : BitVec 5) (g : G) : (Op.umov1 d n).ev g = g.wr d ((getSimdLane (g.v n) 64 1).truncate 64) := rfl

end Q794O
end

section
/-!
# q794 open kernel: lane inserts and byte gathers on values

`ext v, m, n, #15` shifts a byte in; `ins v.b[0], w` replaces the low byte; `ins v.d[i], x` a
64-bit lane.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem toNat_app {n k : Nat} (x : BitVec n) (y : BitVec k) : (x ++ y).toNat = x.toNat * 2 ^ k + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- `ext d, n, m, #15` (as `Op.ev` writes it: `m` high). -/
theorem ext15_eq (m n : BitVec 128) :
    ((m ++ n) >>> ((15#4 : BitVec 4).toNat * 8)).truncate 128 = m.setWidth 120 ++ (n >>> 120).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
    intro h; omega
  · simp [h8]
    rw [if_neg (by omega), show 120 + i - 128 = i - 8 by omega, show decide (i - 8 < 120) = true by simp; omega,
      Bool.true_and]

theorem ext15_val (m n : BitVec 128) :
    (((m ++ n) >>> ((15#4 : BitVec 4).toNat * 8)).truncate 128).toNat = m.toNat % 2 ^ 120 * 256 + n.toNat / 2 ^ 120 := by
  rw [ext15_eq, toNat_app]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := n.isLt
  congr 1
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `ins v.b[0], w` as `execInstPure` writes it. -/
theorem insb_eq (v : BitVec 128) (y : BitVec 64) :
    (v &&& 340282366920938463463374607431768211200#128 ||| BitVec.setWidth 128 y &&& 255#128) =
      (v >>> 8).setWidth 120 ++ y.setWidth 8 := by
  rw [show (340282366920938463463374607431768211200#128 : BitVec 128) = ~~~(BitVec.ofNat 128 (2 ^ 8 - 1)) from by decide,
    show (255#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 8 - 1) from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8]
    rw [show 8 + (i - 8) = i by omega]
    simp; omega

theorem insb_val (v : BitVec 128) (y : BitVec 64) :
    (v &&& 340282366920938463463374607431768211200#128 ||| BitVec.setWidth 128 y &&& 255#128).toNat =
      v.toNat / 256 * 256 + y.toNat % 256 := by
  rw [insb_eq, toNat_app]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  rw [Nat.mod_eq_of_lt (a := v.toNat / 2 ^ 8) (by omega)]
  rfl

/-- `ins v.d[0], x; ins v.d[1], y`. -/
theorem insd_val (v : BitVec 128) (x y : BitVec 64) :
    ((v &&& 340282366920938463444927863358058659840#128 ||| BitVec.setWidth 128 x &&& 18446744073709551615#128)
      &&& 18446744073709551615#128 |||
      (BitVec.setWidth 128 y &&& 18446744073709551615#128) <<< 64).toNat = x.toNat + 2 ^ 64 * y.toNat := by
  have e : ((v &&& 340282366920938463444927863358058659840#128 ||| BitVec.setWidth 128 x &&& 18446744073709551615#128)
      &&& 18446744073709551615#128 |||
      (BitVec.setWidth 128 y &&& 18446744073709551615#128) <<< 64) = y ++ x := by
    rw [show (340282366920938463444927863358058659840#128 : BitVec 128) = ~~~(BitVec.ofNat 128 (2 ^ 64 - 1)) from by decide,
      show (18446744073709551615#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) from rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h : i < 64
    · simp [h]
    · simp [h]
      rw [show decide (i - 64 < 128) = true by simp; omega, show decide (i - 64 < 64) = true by simp; omega]
      simp
  rw [e, toNat_app]; omega

theorem ins_d0_eq (s : State) : execInstPure (Op.ins 31#5 4#5 8#5).instr s =
    (s.writeVReg128 31#5 (s.readVReg128 31#5 &&& 340282366920938463444927863358058659840#128 |||
      BitVec.setWidth 128 (s.readReg64 (Reg.fromZRBits 4#5)) &&& 18446744073709551615#128)).advancePC := by
  simp [Op.instr, execInstPure]

theorem ins_d1_eq (s : State) : execInstPure (Op.ins 31#5 2#5 24#5).instr s =
    (s.writeVReg128 31#5 (s.readVReg128 31#5 &&& 18446744073709551615#128 |||
      (BitVec.setWidth 128 (s.readReg64 (Reg.fromZRBits 2#5)) &&& 18446744073709551615#128) <<< 64)).advancePC := by
  simp [Op.instr, execInstPure]

theorem ins_d01 {s t u : State} (h1 : t = [Op.ins 31#5 4#5 8#5].foldl (fun s op => execInstPure op.instr s) s)
    (h2 : u = [Op.ins 31#5 2#5 24#5].foldl (fun s op => execInstPure op.instr s) t) :
    (u.vregs.read 31#5).toNat = (s.regs.read 4#5).toNat + 2 ^ 64 * (s.regs.read 2#5).toNat := by
  subst h1 h2
  simp only [List.foldl_cons, List.foldl_nil, ins_d0_eq, ins_d1_eq]
  have e1 : ∀ (x : State) (v : BitVec 128), (x.writeVReg128 31#5 v).advancePC.readVReg128 31#5 = v := by
    intro x v; simp [CpuState.writeVReg128, CpuState.advancePC, CpuState.readVReg128, VRegFile.read, VRegFile.write]
  have e2 : ∀ (x : State) (v : BitVec 128) (j : BitVec 5), (x.writeVReg128 31#5 v).advancePC.readReg64 (Reg.fromZRBits j) = x.readReg64 (Reg.fromZRBits j) := by
    intro x v j; rfl
  have e3 : ∀ (x : State) (v : BitVec 128), (x.writeVReg128 31#5 v).advancePC.vregs.read 31#5 = v := by
    intro x v; simp [CpuState.writeVReg128, CpuState.advancePC, VRegFile.read, VRegFile.write]
  rw [e3, e1, e2, insd_val]
  simp [CpuState.readReg64, Reg.fromZRBits, RegFile.read]
end Q794O
end

section
/-!
# q794 open kernel: the AD hash helper (`0x1006900`), with values

Entered by `bl` with `x3` the AD, `x4` its length; returns to `x30` having written only `x3`, `x4`,
`x8`-`x14` and `v20`, with the accumulator advanced over the AD and its padding.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- The registers the helper writes. -/
def HK : List (BitVec 5) := [3#5, 4#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]

theorem ofNat_sub1 (j : Nat) (hj : 1 ≤ j) (h : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (1#12).zeroExtend 64 = BitVec.ofNat 64 (j - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp
  omega

theorem ofNat_sub16 (j : Nat) (hj : 16 ≤ j) (h : j < 2 ^ 64) :
    BitVec.ofNat 64 j - (16#12).zeroExtend 64 = BitVec.ofNat 64 (j - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp
  omega

theorem toNat_small (j : Nat) (h : j < 2 ^ 63) : (BitVec.ofNat 64 j).toNat = j := by
  rw [BitVec.toNat_ofNat]; omega

theorem byte_val (m : Memory) (ea : BitVec 64) :
    (ldVal .W32 (m.readSized .B8 false ea)).toNat % 256 = (m.read8 ea).toNat := by
  have := (m.read8 ea).isLt
  simp [ldVal, Mem.readSized]
  omega

/-- `ins v20.b[0], w11` on values. -/
theorem ins_b0 {s t : State} (he : t = [Op.ins 20#5 11#5 1#5].foldl (fun s op => execInstPure op.instr s) s) :
    (t.vregs.read 20#5).toNat = (s.vregs.read 20#5).toNat / 256 * 256 + (s.regs.read 11#5).toNat % 256 := by
  subst he
  simp only [List.foldl_cons, List.foldl_nil, Op.instr]
  simp [execInstPure]
  rw [← insb_val]
  simp [CpuState.writeVReg128, CpuState.advancePC, VRegFile.read, VRegFile.write, CpuState.readVReg128,
    CpuState.readReg64, Reg.fromZRBits, RegFile.read]

/-- `ext v20, v20, v20, #15` on values. -/
theorem ext_20 {s t : State} (he : t = [Op.ext 20#5 20#5 20#5 15#4].foldl (fun s op => execInstPure op.instr s) s) :
    (t.vregs.read 20#5).toNat = (s.vregs.read 20#5).toNat % 2 ^ 120 * 256 + (s.vregs.read 20#5).toNat / 2 ^ 120 := by
  rw [blk_v (by decide) he]
  simp only [run, List.foldl, Op.ev, G.wv_v, if_true]
  exact ext15_val _ _

theorem pure_trans3 {D1 D2 D3 V1 V2 V3 : List (BitVec 5)} {s t u v : State} (h1 : Pure D1 V1 s t)
    (h2 : Pure D2 V2 t u) (h3 : Pure D3 V3 u v) : Pure (D1 ++ D2 ++ D3) (V1 ++ V2 ++ V3) s v :=
  (h1.trans h2).trans h3

theorem le_cons_rb (m : Memory) (a : BitVec 64) (j n : Nat) :
    leBytesToNum (readBytes m (a + BitVec.ofNat 64 j) (n + 1)) =
      (m.read8 (a + BitVec.ofNat 64 j)).toNat + 256 * leBytesToNum (readBytes m (a + BitVec.ofNat 64 (j + 1)) n) := by
  rw [Poly.rb_succ, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem leBytesToNum_lt (x : List (BitVec 8)) : leBytesToNum x < 256 ^ x.length := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.foldr_cons, List.length_cons] at *
    have := b.isLt
    rw [Nat.pow_succ]
    have h2 : (List.foldr (fun b acc => b.toNat + 256 * acc) 0 x + 1) * 256 ≤ 256 ^ x.length * 256 :=
      Nat.mul_le_mul_right _ ih
    simp only [Nat.add_mul] at h2
    simp at this
    omega

theorem le_rb_lt (m : Memory) (a : BitVec 64) (n : Nat) : leBytesToNum (readBytes m a n) < 2 ^ (8 * n) := by
  have := leBytesToNum_lt (readBytes m a n)
  rw [Poly.len_rb] at this
  rw [Nat.pow_mul]; exact this

/-- Splitting a full block off a padded message. -/
theorem acc_split16 (R A : Nat) (m : Memory) (a : BitVec 64) (L : Nat) (hL : 16 ≤ L) :
    accumulate R A (readBytes m a L ++ pad16 (readBytes m a L)) =
      accumulate R (accumulate R A (readBytes m a 16))
        (readBytes m (a + 0x10#64) (L - 16) ++ pad16 (readBytes m (a + 0x10#64) (L - 16))) := by
  have e : readBytes m a L = readBytes m a 16 ++ readBytes m (a + 0x10#64) (L - 16) := by
    rw [← Poly.rb_add, show 16 + (L - 16) = L by omega]
  have p : pad16 (readBytes m a L) = pad16 (readBytes m (a + 0x10#64) (L - 16)) := by
    unfold pad16; rw [Poly.len_rb, Poly.len_rb, show L % 16 = (L - 16) % 16 by omega]
  rw [p, e, List.append_assoc, Poly.accumulate_append R 1 _ _ _ (by rw [Poly.len_rb])]

theorem p5994_v (g : G) : (run p5994 g).v 20#5 = 0#128 := by
  show (g.wv 20#5 (g.v 20#5 ^^^ g.v 20#5)).v 20#5 = 0#128
  rw [G.wv_v, if_pos rfl, BitVec.xor_self]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- One pass of the byte loop body (`0x100699c`-`0x10069a8`), up to the `b.ge`. -/
theorem hbody (r a : BitVec 64) (j : Nat) (hj : j < 2 ^ 63)
    (hrd : ∀ b, IsReadable (C.E b).mem (a + BitVec.ofNat 64 j))
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x599c)
    (h3 : ∀ b, (S b).regs.read 3 = a) (h4 : ∀ b, (S b).regs.read 4 = BitVec.ofNat 64 j)
    (h30 : ∀ b, (S b).regs.read 30 = r) (X : Bool → Nat) (hX : ∀ b, X b < 2 ^ 120)
    (hv : ∀ b, ((S b).vregs.read 20#5).toNat = X b)
    (h : ∀ T, I C T → (∀ b, Pure [11#5, 4#5] [20#5] (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x59ac) →
      (∀ b, (T b).regs.read 3 = a) → (∀ b, (T b).regs.read 4 = BitVec.ofNat 64 j - (1#12).zeroExtend 64) →
      (∀ b, (T b).regs.read 30 = r) →
      (∀ b, (T b).pstate = Poly.cmpf (BitVec.ofNat 64 j) ((1#12).zeroExtend 64)) →
      (∀ b, ((T b).vregs.read 20#5).toNat = X b * 256 + ((S b).mem.read8 (a + BitVec.ofNat 64 j)).toNat) →
      Reach k C.E T Q) :
    Reach k C.E S Q := by
  refine cblk p599c 0x599c hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_) (hdl := p599c_dec)
  rw [p599c_len] at hpc1
  refine cldr 0x59a0 .W32 .B8 11#5 (.RegOffset (.gpr 3#5) (.gpr 4#5) .UXTX 0) (a + BitVec.ofNat 64 j)
    hI1 hpc1 (fun b => ?_) (fun b i hi => ?_) (fun T2 hI2 hp2 e2 hpc2 => ?_)
  · have e3 : (T1 b).regs.read 3 = a := ((hp1 b).regs 3 (by decide)).trans (h3 b)
    have e4 : (T1 b).regs.read 4 = BitVec.ofNat 64 j := ((hp1 b).regs 4 (by decide)).trans (h4 b)
    simp only [evalAddrMode, extendVal, CpuState.readReg64]
    simp
    exact congrArg₂ (· + ·) e3 e4
  · simp only [MemWidth.bytes] at hi
    rw [show i = 0 by omega]; simpa using hrd b
  refine cblk p59a4 0x59a4 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_) (hdl := p59a4_dec)
  rw [p59a4_len] at hpc3
  refine cop (.subsi 4#5 4#5 1#12) 0x59a8 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have hp := fun b => pure_trans3 ((hp1 b).trans (hp2 b)) (hp3 b) (hp4 b)
  have v4 := fun b => v_subsi (T3 b) 4#5 4#5 1#12 (by decide) (by decide)
  have e4 : ∀ b, (T3 b).regs.read 4 = BitVec.ofNat 64 j := fun b =>
    (((hp1 b).trans (hp2 b)).trans (hp3 b)).regs 4 (by decide) |>.trans (h4 b)
  refine h T4 hI4 (fun b => (hp b).mono (by decide) (by decide)) hpc4 (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_)
  · exact ((hp b).regs 3 (by decide)).trans (h3 b)
  · rw [he4 b]; exact (v4 b).1.trans (congrArg (· - _) (e4 b))
  · exact ((hp b).regs 30 (by decide)).trans (h30 b)
  · rw [he4 b]; exact (v4 b).2.trans (congrArg (Poly.cmpf · _) (e4 b))
  · rw [(hp4 b).vregs 20#5 (by decide), ins_b0 (he3 b), (hp2 b).vregs 20#5 (by decide), ext_20 (he1 b),
      hv b, e2 b, byte_val, (hp1 b).mem]
    have := hX b
    rw [Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this]
    omega

/-- The byte loop (`0x100699c`): `x4 = j` counts down; bytes `j+1 .. L-1` are in `v20`. -/
theorem hbyte (r a : BitVec 64) (L : Nat) (hL : L < 16) (A : Bool → Nat)
    (hrd : ∀ b, ∀ i, i < L → IsReadable (C.E b).mem (a + BitVec.ofNat 64 i)) :
    ∀ j, j < L → ∀ {S : Bool → State}, I C S → (∀ b, (S b).pc = pcOf 0x599c) →
      (∀ b, (S b).regs.read 3 = a) → (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 j) →
      (∀ b, (S b).regs.read 30 = r) →
      (∀ b, ((S b).vregs.read 20#5).toNat = leBytesToNum (readBytes (S b).mem (a + BitVec.ofNat 64 (j + 1)) (L - (j + 1)))) →
      (∀ b, HSs (A b) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure HK [20#5] (S b) (T b)) → (∀ b, (T b).pc = r) →
        (∀ b, HSs ((RR C b) * (A b + leBytesToNum (readBytes (S b).mem a L) + 2 ^ 128) % p1305) (T b)) →
        Reach k C.E T Q) →
      Reach k C.E S Q := by
  intro j
  induction j with
  | zero =>
    intro hj S hI hpc h3 h4 h30 hv hH hx h
    refine hbody r a 0 (by omega) (fun b => hrd b 0 hj) hI hpc h3 h4 h30
      (fun b => leBytesToNum (readBytes (S b).mem (a + BitVec.ofNat 64 (0 + 1)) (L - (0 + 1))))
      (fun b => by have := le_rb_lt (S b).mem (a + BitVec.ofNat 64 (0 + 1)) (L - (0 + 1))
                   exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))) hv
      (fun T4 hI4 hk4 hpc4 e3 e4 e30 eps ev => ?_)
    refine cbn 0x59ac .GE 0xfffffffffffffff0#64 hI4 hpc4 (fun b => by rw [eps b]; decide) (fun T5 hI5 hp5 _ hpc5 => ?_)
    refine cblk p59b0 0x59b0 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_) (hdl := p59b0_dec)
    rw [p59b0_len] at hpc6
    refine cret 0x5a2c r hI6 hpc6 (fun b => ?_) (fun T7 hI7 hp7 hpc7 => ?_)
    · exact ((hp5 b).trans (hp6 b)).regs 30 (by decide) |>.trans (e30 b)
    have p47 := fun b => (hk4 b).trans (hp5 b)
    refine h T7 hI7 (fun b => (((p47 b).trans (hp6 b)).trans (hp7 b)).mono
        (by decide) (by decide)) hpc7 (fun b => ?_)
    have hs : p59b0 = [Op.umov0 11#5 20#5, Op.umov1 12#5 20#5] ++ PB := rfl
    rw [hs] at he6
    have H := hs_upb 20#5 (he6 b) (RR C b) (A b) ((hx b).keep (p47 b).keep).x15 ((hx b).keep (p47 b).keep).rk
      ((hH b).keep (p47 b).keep)
    have ev5 : ((T5 b).vregs.read 20#5).toNat = leBytesToNum (readBytes (S b).mem a L) := by
      rw [(hp5 b).vregs 20#5 (by decide), ev b]
      have e := le_cons_rb (S b).mem a 0 (L - 1)
      rw [show L - 1 + 1 = L by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
      rw [e]
      simp only [BitVec.add_zero, Nat.zero_add] at *
      omega
    rw [ev5] at H
    exact H.keep (hp7 b).keep
  | succ j ih =>
    intro hj S hI hpc h3 h4 h30 hv hH hx h
    refine hbody r a (j + 1) (by omega) (fun b => hrd b _ hj) hI hpc h3 h4 h30
      (fun b => leBytesToNum (readBytes (S b).mem (a + BitVec.ofNat 64 (j + 1 + 1)) (L - (j + 1 + 1))))
      (fun b => by have := le_rb_lt (S b).mem (a + BitVec.ofNat 64 (j + 1 + 1)) (L - (j + 1 + 1))
                   exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))) hv
      (fun T4 hI4 hk4 hpc4 e3 e4 e30 eps ev => ?_)
    have ge : ∀ b, ConditionHolds .GE (T4 b).pstate = true := fun b => by
      rw [eps b, cond_ge _ _ (by rw [toNat_small _ (by omega)]; omega) (by decide)]
      simp [toNat_small _ (show j + 1 < 2 ^ 63 by omega)]
    refine cbt 0x59ac 0x599c .GE 0xfffffffffffffff0#64 hI4 hpc4 ge (fun T5 hI5 hp5 _ hpc5 => ?_)
    have p45 := fun b => (hk4 b).trans (hp5 b)
    have hm : ∀ b, (T5 b).mem = (S b).mem := fun b => (p45 b).mem
    refine ih (by omega) hI5 hpc5 (fun b => ((hp5 b).regs 3 (by decide)).trans (e3 b))
      (fun b => ?_) (fun b => ((hp5 b).regs 30 (by decide)).trans (e30 b)) (fun b => ?_)
      (fun b => (hH b).keep (p45 b).keep) (fun b => (hx b).keep (p45 b).keep)
      (fun T hT hpT hpcT hHT => h T hT (fun b => ((p45 b).trans (hpT b)).mono (by decide) (by decide)) hpcT
        (fun b => by rw [← hm b]; exact hHT b))
    · rw [(hp5 b).regs 4 (by decide), e4 b, ofNat_sub1 _ (by omega) (by omega)]
      rfl
    · rw [(hp5 b).vregs 20#5 (by decide), ev b, hm b]
      have e := le_cons_rb (S b).mem a (j + 1) (L - (j + 1 + 1))
      rw [show L - (j + 1 + 1) + 1 = L - (j + 1) by omega] at e
      rw [e]
      omega

/-- The helper, entered at `0x1006900` with `x3 = a` and `x4 = L`. -/
theorem helper (r : BitVec 64) : ∀ (L : Nat) (a : BitVec 64) (A : Bool → Nat) {S : Bool → State}, I C S →
    (∀ b, (S b).pc = pcOf 0x5900) → (∀ b, (S b).regs.read 3 = a) →
    (∀ b, (S b).regs.read 4 = BitVec.ofNat 64 L) → (∀ b, (S b).regs.read 30 = r) →
    (∀ b, ∀ i, i < L → IsReadable (C.E b).mem (a + BitVec.ofNat 64 i)) → L < 2 ^ 63 →
    (∀ b, readBytes (S b).mem a L = readBytes (C.E b).mem a L) →
    (∀ b, HSs (A b) (S b)) → (∀ b, Hx C b (S b)) →
    (∀ T, I C T → (∀ b, Pure HK [20#5] (S b) (T b)) → (∀ b, (T b).pc = r) →
      (∀ b, HSs (accumulate (RR C b) (A b) (readBytes (C.E b).mem a L ++ pad16 (readBytes (C.E b).mem a L))) (T b)) →
      Reach k C.E T Q) →
    Reach k C.E S Q := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a A S hI hpc h3 h4 h30 hrd hL hmem hH hx h
  by_cases hz : L = 0
  · subst hz
    refine ccbn 0x5900 true 4#5 8#64 _ hI hpc h4 (by decide) (fun T1 hI1 hp1 _ hpc1 => ?_)
    refine cret 0x5904 r hI1 hpc1 (fun b => ((hp1 b).regs 30 (by decide)).trans (h30 b))
      (fun T2 hI2 hp2 hpc2 => h T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).mono (by decide) (by decide)) hpc2
        (fun b => ?_))
    have := (hH b).keep ((hp1 b).trans (hp2 b)).keep
    simpa [readBytes, pad16, accumulate] using this
  have hL0 : (BitVec.ofNat 64 L == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro e; have := congrArg BitVec.toNat e; rw [toNat_small _ hL] at this; simp at this; omega
  refine ccbt 0x5900 0x5908 true 4#5 8#64 _ hI hpc h4 hL0
    (fun T1 hI1 hp1 _ hpc1 => ?_)
  have e4 : ∀ b, (T1 b).regs.read 4#5 = BitVec.ofNat 64 L := fun b => ((hp1 b).regs 4 (by decide)).trans (h4 b)
  refine cop (.cmpi 4#5 16#12) 0x5908 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have ps2 : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 L) ((16#12).zeroExtend 64) := fun b => by
    rw [he2 b]; exact (v_cmpi _ 4#5 16#12 (by decide)).trans (congrArg (Poly.cmpf · _) (e4 b))
  have p12 := fun b => (hp1 b).trans (hp2 b)
  by_cases h16 : L < 16
  · have lt : ∀ b, ConditionHolds .LT (T2 b).pstate = true := fun b => by
      rw [ps2 b, cond_lt _ _ (by rw [toNat_small _ hL]; omega) (by decide)]
      simp [toNat_small _ hL]; omega
    refine cbt 0x590c 0x5990 .LT 0x84#64 hI2 hpc2 lt (fun T3 hI3 hp3 _ hpc3 => ?_)
    have p13 := fun b => (p12 b).trans (hp3 b)
    refine ccbn 0x5990 false 4#5 0x9c#64 _ hI3 hpc3 (fun b => ((p13 b).regs 4 (by decide)).trans (h4 b))
      hL0 (fun T4 hI4 hp4 _ hpc4 => ?_)
    refine cblk p5994 0x5994 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_) (hdl := p5994_dec)
    rw [p5994_len] at hpc5
    refine cop (.subi 4#5 4#5 1#12) 0x5998 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
    have p15 := fun b => ((p13 b).trans (hp4 b)).trans (hp5 b)
    have p16 := fun b => (p15 b).trans (hp6 b)
    refine hbyte r a L h16 A hrd (L - 1) (by omega) hI6 hpc6
      (fun b => ((p16 b).regs 3 (by decide)).trans (h3 b)) (fun b => ?_)
      (fun b => ((p16 b).regs 30 (by decide)).trans (h30 b)) (fun b => ?_)
      (fun b => (hH b).keep (p16 b).keep) (fun b => (hx b).keep (p16 b).keep)
      (fun T hT hpT hpcT hHT => h T hT (fun b => ((p16 b).trans (hpT b)).mono (by decide) (by decide)) hpcT
        (fun b => ?_))
    · rw [he6 b]
      refine (v_subi _ 4#5 4#5 1#12 (by decide) (by decide)).trans ?_
      rw [show (T5 b).regs.read 4#5 = BitVec.ofNat 64 L from ((p15 b).regs 4 (by decide)).trans (h4 b),
        ofNat_sub1 _ (by omega) (by omega)]
    · rw [(hp6 b).vregs 20#5 (by decide), blk_v (by decide) (he5 b)]
      rw [p5994_v, show L - (L - 1 + 1) = 0 by omega]; rfl
    · have e := acc_pad (RR C b) (A b) (C.E b).mem a 0 L h16
      rw [if_neg hz, Nat.mul_zero, Nat.zero_add] at e
      rw [e, show readBytes (C.E b).mem a 0 = [] from rfl, show a + 0#64 = a from BitVec.add_zero a,
        show accumulate (RR C b) (A b) [] = A b from rfl]
      have := hHT b
      rw [(p16 b).mem, hmem b] at this
      exact this
  · have lt : ∀ b, ConditionHolds .LT (T2 b).pstate = false := fun b => by
      rw [ps2 b, cond_lt _ _ (by rw [toNat_small _ hL]; omega) (by decide)]
      simp [toNat_small _ hL]; omega
    refine cbn 0x590c .LT 0x84#64 hI2 hpc2 lt (fun T3 hI3 hp3 _ hpc3 => ?_)
    have p13 := fun b => (p12 b).trans (hp3 b)
    refine cldp_post 0x5910 11#5 12#5 3#5 0x10#64 a hI3 hpc3
      (fun b => ((p13 b).regs 3 (by decide)).trans (h3 b)) (fun b i hi => hrd b i (by omega))
      (fun T4 hI4 hp4 e34 e11 e12 hpc4 => ?_)
    refine cblk p5914 0x5914 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_) (hdl := p5914_dec)
    rw [p5914_len] at hpc5
    refine cop (.subi 4#5 4#5 16#12) 0x5988 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
    refine cb 0x598c 0x5900 0xffffffffffffff74#64 hI6 hpc6 (fun T7 hI7 hp7 _ hpc7 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    have p15 := fun b => (p14 b).trans (hp5 b)
    have p57 := fun b => (hp5 b).trans ((hp6 b).trans (hp7 b))
    have p17 := fun b => (p15 b).trans ((hp6 b).trans (hp7 b))
    have m16 : ∀ b, readBytes (S b).mem a 16 = readBytes (C.E b).mem a 16 := fun b => by
      have := hmem b
      rw [show L = 16 + (L - 16) by omega, Poly.rb_add, Poly.rb_add] at this
      exact (List.append_inj this (by simp [Poly.len_rb])).1
    have H5 : ∀ b, HSs (accumulate (RR C b) (A b) (readBytes (C.E b).mem a 16)) (T5 b) := fun b => by
      refine hs_pb (he5 b) (RR C b) (A b) _ (Poly.len_rb _ _ _) ?_ ((hx b).keep (p14 b).keep).x15
        ((hx b).keep (p14 b).keep).rk ((hH b).keep (p14 b).keep)
      rw [e11 b, e12 b, le_pair, (p13 b).mem, m16 b]
    refine ih (L - 16) (by omega) (a + 0x10#64) (fun b => accumulate (RR C b) (A b) (readBytes (C.E b).mem a 16))
      hI7 hpc7
      (fun b => ((p57 b).regs 3 (by decide)).trans (e34 b)) (fun b => ?_)
      (fun b => ((p17 b).regs 30 (by decide)).trans (h30 b))
      (fun b i hi => ?_) (by omega) (fun b => ?_) (fun b => (H5 b).keep ((hp6 b).trans (hp7 b)).keep)
      (fun b => (hx b).keep (p17 b).keep)
      (fun T hT hpT hpcT hHT => h T hT (fun b => ((p17 b).trans (hpT b)).mono (by decide) (by decide)) hpcT
        (fun b => by rw [acc_split16 _ _ _ _ _ (by omega)]; exact hHT b))
    · rw [(hp7 b).regs 4 (by decide), he6 b]
      refine (v_subi _ 4#5 4#5 16#12 (by decide) (by decide)).trans ?_
      rw [show (T5 b).regs.read 4#5 = BitVec.ofNat 64 L from ((p15 b).regs 4 (by decide)).trans (h4 b),
        ofNat_sub16 _ (by omega) (by omega)]
    · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs]
      exact hrd b _ (by omega)
    · have := hmem b
      rw [show L = 16 + (L - 16) by omega, Poly.rb_add, Poly.rb_add] at this
      rw [(p17 b).mem]
      exact (List.append_inj this (by simp [Poly.len_rb])).2

end

end Q794O
end

section
/-!
# q794 open kernel: the length block, the final reduction and the tag store (`0x1007a30`)
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem rb_stp (s : State) (d : BitVec 64) :
    readBytes (stpMem s d) d 16 =
      numTo16LeBytes ((s.regs.read 8#5).toNat + 2 ^ 64 * (s.regs.read 9#5).toNat) := by
  have hl : (readBytes (stpMem s d) d 16).length = 16 := Poly.len_rb _ _ _
  rw [← numTo16_le _ hl, ← le_pair]
  unfold stpMem
  have ap : Apart d 8 (d + 8#64) 8 := by
    have := Q794O.apartF d 0 8 (by omega) (by omega) (by omega)
    simpa using this
  rw [read64_write64_apart _ _ _ _ ap, read64_write64_same, read64_write64_same, rd64 _ _ (by decide),
    rd64 _ _ (by decide)]

theorem p7a30_split : p7a30 = ([Op.umov0 11#5 31#5, Op.umov1 12#5 31#5] ++ PB) ++ FR := by decide

/-- The tag from the accumulator over the padded AD and ciphertext. -/
theorem tag_eq (C : Ctx) (b : Bool) (H : Nat) (x8 x9 : BitVec 64)
    (hH : H = RR C b * (accumulate (RR C b) (A0 C b) (readBytes (C.E b).mem C.P.inp C.P.n ++
      pad16 (readBytes (C.E b).mem C.P.inp C.P.n)) + (C.P.adLen + 2 ^ 64 * C.P.n) + 2 ^ 128) % p1305)
    (hx : x8.toNat + 2 ^ 64 * x9.toNat = (H % p1305 + SS C b) % 2 ^ 128) :
    numTo16LeBytes (x8.toNat + 2 ^ 64 * x9.toNat) =
      aeadTag (key C b) (nonce C b) (aad C b) (readBytes (C.E b).mem C.P.inp C.P.n) := by
  have hn := (C.env b).nLt
  have ha := (C.env b).adLt
  unfold aeadTag poly1305Mac
  rw [hx, numTo16_mod, acc_mac]
  have e1 : (aad C b).length = C.P.adLen := Poly.len_rb _ _ _
  have e2 : (readBytes (C.E b).mem C.P.inp C.P.n).length = C.P.n := Poly.len_rb _ _ _
  rw [e1, e2, Nat.mod_eq_of_lt (show C.P.adLen < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show C.P.n < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (show H < p1305 from by rw [hH]; exact Nat.mod_lt _ (by decide)), hH]
  rfl

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- From `0x1007a30` (all of the ciphertext and its padding hashed) to the return. -/
theorem final (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x7a30)
    (h5 : ∀ b, (S b).regs.read 5#5 = C.P.data)
    (hH : ∀ b, HSs (accumulate (RR C b) (A0 C b) (readBytes (C.E b).mem C.P.inp C.P.n ++
      pad16 (readBytes (C.E b).mem C.P.inp C.P.n))) (S b))
    (hx : ∀ b, Hx C b (S b)) :
    Reach k C.E S (fun T => ∀ b, RetL C.A (C.E b) (T b) ∧ readBytes (T b).mem C.P.data 16 =
      aeadTag (key C b) (nonce C b) (aad C b) (readBytes (C.E b).mem C.P.inp C.P.n)) := by
  refine cblk p7a30 0x7a30 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_) (hdl := p7a30_dec)
  rw [p7a30_len] at hpc1
  refine reach_mono (fin hfr hI1 hpc1 (fun b => ((hp1 b).regs 5#5 (by decide)).trans (h5 b))) ?_
  intro T hT b
  refine ⟨(hT b).1, ?_⟩
  rw [(hT b).2, rb_stp]
  have he := he1 b
  rw [p7a30_split, List.foldl_append] at he
  have hM := hs_upb 31#5 rfl (RR C b) _ (hx b).x15 (hx b).rk (hH b)
  rw [(hx b).v31] at hM
  generalize hMd : List.foldl (fun s op => execInstPure op.instr s) (S b)
    ([Op.umov0 11#5 31#5, Op.umov1 12#5 31#5] ++ PB) = M at he hM
  have hpM : Pure (([Op.umov0 11#5 31#5, Op.umov1 12#5 31#5] ++ PB).flatMap Op.dst) [] (S b) M := by
    rw [← hMd]
    exact (blk_pure _ (by decide) (S b)).mono (fun j h => h) (by decide)
  have h15 : M.regs.read 15#5 = 1#64 := (hpM.regs 15#5 (by decide)).trans (hx b).x15
  have h27 : M.vregs.read 27#5 = (S b).vregs.read 27#5 := hpM.vregs 27#5 (by decide)
  have fr := fr_spec (G.of M) h15 hM.2
  rw [← blk_r FR_ok he 8#5, ← blk_r FR_ok he 9#5] at fr
  refine tag_eq C b _ _ _ rfl ?_
  rw [fr, G.of_v, h27, (hx b).v27]
  congr 2
  exact hM.1

end

end Q794O
end

section
/-!
# q794 open kernel: carried registers and the setup after the prologue (`0x1007bd8`)

`adr x11, CONSTS; ld1 {v24-v27}, [x11]; ld1 {v28-v30}, [x5]; mov x15, #1; mov x8-x10, #0;
mov v31.d[0], x4; mov v31.d[1], x2; cmp x2, #128; b.le open_128`.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- Registers `js` hold `f` in both runs. -/
def RV (S : Bool → State) (js : List (BitVec 5)) (f : BitVec 5 → BitVec 64) : Prop :=
  ∀ b, ∀ j ∈ js, (S b).regs.read j = f j

theorem RV.keepS {S T : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64}
    {D VD : List (BitVec 5)} (h : RV S js f) (hk : ∀ b, Keep D VD (S b) (T b))
    (hjs : ∀ i ∈ js, i ∉ D := by decide) : RV T js f :=
  fun b j hj => (hk b).regs j (hjs j hj) |>.trans (h b j hj)

theorem RV.get {S : Bool → State} {js : List (BitVec 5)} {f : BitVec 5 → BitVec 64} (h : RV S js f)
    (j : BitVec 5) (v : BitVec 64) (hv : f j = v) (hj : j ∈ js := by decide) (b : Bool) :
    (S b).regs.read j = v := (h b j hj).trans hv

theorem nlt (C : Ctx) : C.P.n < 2 ^ 38 := by have := (C.env false).nLt; omega

theorem inbuf1 (x : BitVec 64) (len i : Nat) (hb : x.toNat + len ≤ 2 ^ 64) (h : i < len) :
    InBuf (x, len) (x + BitVec.ofNat 64 i) := by
  have := inbuf_add x len 0 i hb (by omega)
  simpa using this

theorem ofNat_sub_ofNat (a c : Nat) (h : c ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_beq0 (v : Nat) (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v == 0#64) = decide (v = 0) := by
  by_cases h : v = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 v ≠ 0#64 := fun e => h (by
      have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega)
    simp [h, this]

theorem rw_rd {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a := ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ i, i < 16 → m.read8 (a + BitVec.ofNat 64 i) = m'.read8 (a + BitVec.ofNat 64 i)) :
    m.read128 a = m'.read128 a := by
  apply BitVec.eq_of_toNat_eq
  rw [le_read128, le_read128, rb_congr h]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- The arguments' values. -/
def argsF (C : Ctx) : BitVec 5 → BitVec 64 := fun i =>
  if i = 0#5 then C.P.out else if i = 1#5 then C.P.inp else if i = 2#5 then BitVec.ofNat 64 C.P.n
  else if i = 3#5 then C.P.ad else if i = 4#5 then BitVec.ofNat 64 C.P.adLen else C.P.data

/-- The arguments in `x0`–`x5`. -/
abbrev Args (C : Ctx) (S : Bool → State) : Prop := RV S [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] (argsF C)

/-- A byte neither in the frame nor in the output is as on entry. -/
theorem mem_E {S : Bool → State} (hI : I C S) (b : Bool) {a : BitVec 64} (h1 : ¬ Frame C.P a)
    (h2 : ¬ OutB C.P a) : (S b).mem.read8 a = (C.E b).mem.read8 a :=
  ((hI b).w2.rd a h2).trans ((C.env b).w1.rd a h1)

theorem data_E {S : Bool → State} (hI : I C S) (b : Bool) (o : Nat) (ho : o + 16 ≤ 48) :
    (S b).mem.read128 (C.P.data + BitVec.ofNat 64 o) = (C.E b).mem.read128 (C.P.data + BitVec.ofNat 64 o) := by
  have hE := C.env b
  refine read128_congr fun i hi => ?_
  rw [ofs]
  have hd := inbuf1 C.P.data 48 (o + i) hE.bData (by omega)
  exact mem_E hI b (hE.dataNotFrame _ hd) (hE.dataNotOut _ hd)

theorem rod_E {S : Bool → State} (hI : I C S) (b : Bool) (himg : ImageLoaded (C.E b)) (j : Nat) (hj : j < 4) :
    (S b).mem.read128 (0x1000400#64 + BitVec.ofNat 64 (16 * j)) =
      (C.E b).mem.read128 (0x1000400#64 + BitVec.ofNat 64 (16 * j)) := by
  have hE := C.env b
  refine read128_congr fun i hi => ?_
  rw [ofs]
  refine ((hI b).wrote hE).rd _ (fun hA => rod_notRw _ himg _ (by omega) (hE.aRw _ hA))

/-- `adr xd, off`. -/
theorem cadr (o : Nat) (d : BitVec 5) (off v : BitVec 64) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o)
    (h : ∀ T, I C T → (∀ b, Pure [d] [] (S b) (T b)) → (∀ b, (T b).regs.read d = v) →
      (∀ b, (T b).pc = pcOf (o + 4)) → Reach k C.E T Q)
    (hdl : decode (word o) = some (.adr false (.gpr d) off) := by decide +kernel)
    (hk : InK o := by decide) (hv : pcOf o + off = v := by decide) (hd : d ≠ 31#5 := by decide)
    (hD : Scratch [d] := by decide) : Reach k C.E S Q := by
  let T := fun b => ((S b).writeReg64 (.gpr d) v).advancePC
  have hp : ∀ b, Pure [d] [] (S b) (T b) := fun b =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => by
      have : j ≠ d := by simpa using hj
      simp [T, CpuState.advancePC, CpuState.writeReg64, hd, RegFile.read, RegFile.write, this],
      fun _ _ => rfl⟩
  have hT : I C T := hI.of_pure hp hD
  refine kxp C.ra o hk _ T hdl hI.good hpc (fun b => ?_) (I.sp_le hT)
    (h T hT hp (fun b => ?_) (fun b => ?_)) (by simp) rfl (fun _ _ => rfl)
  · simp only [execInstPure, Bool.false_eq_true, if_false, hpc b, hv, T]
  · simp [T, CpuState.advancePC, CpuState.writeReg64, hd, RegFile.read, RegFile.write]
  · simp [T, CpuState.advancePC, CpuState.writeReg64, hpc b, pcOf_add4]

/-- What the setup leaves. -/
structure Rdy (C : Ctx) (b : Bool) (s : State) : Prop where
  v24 : s.vregs.read 24#5 = constsV
  v26 : s.vregs.read 26#5 = rol8V
  v27 : s.vregs.read 27#5 = clampV
  v28 : s.vregs.read 28#5 = (C.E b).mem.read128 C.P.data
  v29 : s.vregs.read 29#5 = (C.E b).mem.read128 (C.P.data + 16#64)
  v30 : s.vregs.read 30#5 = (C.E b).mem.read128 (C.P.data + 32#64)
  x15 : s.regs.read 15#5 = 1#64
  hs : HSs 0 s
  v31 : (s.vregs.read 31#5).toNat = C.P.adLen + 2 ^ 64 * C.P.n
  mem : s.mem = C.M1 b

theorem Rdy.keep {b : Bool} {s t : State} {D VD : List (BitVec 5)} (h : Rdy C b s) (hp : Pure D VD s t)
    (hok : (!(D.contains 15#5) && HsOk D && !(VD.contains 24#5) && !(VD.contains 26#5) && !(VD.contains 27#5) &&
      !(VD.contains 28#5) && !(VD.contains 29#5) && !(VD.contains 30#5) && !(VD.contains 31#5)) = true := by decide) :
    Rdy C b t := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := hok
  exact ⟨(hp.vregs _ a3).trans h.v24, (hp.vregs _ a4).trans h.v26, (hp.vregs _ a5).trans h.v27,
    (hp.vregs _ a6).trans h.v28, (hp.vregs _ a7).trans h.v29, (hp.vregs _ a8).trans h.v30,
    (hp.regs _ a1).trans h.x15, h.hs.keep hp.keep (by simpa [HsOk] using a2), by rw [hp.vregs _ a9]; exact h.v31,
    hp.mem.trans h.mem⟩

theorem rv_args {S T : Bool → State} (h : Args C S) {D VD : List (BitVec 5)} (hk : ∀ b, Keep D VD (S b) (T b))
    (hjs : ∀ i ∈ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5], i ∉ D := by decide) : Args C T := h.keepS hk hjs

/-- The setup, to the branch on `n ≤ 128`. -/
theorem setup (himg : ∀ b, ImageLoaded (C.E b)) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf 0x6bd8) (hA : Args C S) (hm : ∀ b, (S b).mem = C.M1 b)
    (K128 : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x7afc) → Args C T → (∀ b, Rdy C b (T b)) → C.P.n ≤ 128 →
      Reach k C.E T Q)
    (Kbig : ∀ T, I C T → (∀ b, (T b).pc = pcOf 0x6c08) → Args C T → (∀ b, Rdy C b (T b)) → 128 < C.P.n →
      Reach k C.E T Q) :
    Reach k C.E S Q := by
  have hn := nlt C
  have hE := C.env
  refine cblk p6bd8 0x6bd8 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p6bd8_dec)
  rw [p6bd8_len] at hpc1
  refine cadr 0x6bdc 11#5 0xffffffffffff8824#64 0x1000400#64 hI1 hpc1 (fun T2 hI2 hp2 e2 hpc2 => ?_)
  refine cld1 0x6be0 4 0#2 11#5 0x18#5 0#5 false 0x1000400#64 hI2 hpc2 e2
    (fun b i hi => (hE b).rdRo i (by omega)) (fun T3 hI3 hp3 e3 v3 hpc3 => ?_)
  have hA3 : Args C T3 := rv_args hA (fun b => ((hp1 b).trans ((hp2 b).trans (hp3 b))).keep)
  refine cld1 0x6be4 3 0#2 5#5 0x1c#5 0#5 false C.P.data hI3 hpc3 (hA3.get 5#5 _ rfl)
    (fun b i hi => rw_rd ((hE b).aRw _ ((hE b).dataA _ (inbuf1 _ _ _ (hE b).bData (by omega)))))
    (fun T4 hI4 hp4 e4 v4 hpc4 => ?_)
  refine cblk [.movz 15#5 1#16, .movz 8#5 0#16, .movz 9#5 0#16, .movz 10#5 0#16] 0x6be8 hI4 hpc4
    (fun T5 hI5 hp5 hpc5 he5 => ?_)
  refine cblk [.ins 31#5 4#5 8#5] 0x6bf8 hI5 hpc5 (fun T6 hI6 hp6 hpc6 he6 => ?_)
  refine cblk [.ins 31#5 2#5 24#5] 0x6bfc hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  refine cop (.cmpi 2#5 128#12) 0x6c00 hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
  have p48 := fun b => ((hp5 b).trans (hp6 b)).trans ((hp7 b).trans (hp8 b))
  have hA8 : Args C T8 := fun b j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (((hp4 b).trans (p48 b)).regs _ (by decide)).trans (hA3 b _ (by decide))
    · exact (((hp4 b).trans (p48 b)).regs _ (by decide)).trans (hA3 b _ (by decide))
    · exact (((hp4 b).trans (p48 b)).regs _ (by decide)).trans (hA3 b _ (by decide))
    · exact (((hp4 b).trans (p48 b)).regs _ (by decide)).trans (hA3 b _ (by decide))
    · exact (((hp4 b).trans (p48 b)).regs _ (by decide)).trans (hA3 b _ (by decide))
    · exact ((p48 b).regs _ (by decide)).trans ((e4 b).trans (if_neg (by decide)))
  have ps : ∀ b, (T8 b).pstate = Poly.cmpf (BitVec.ofNat 64 C.P.n) ((128#12).zeroExtend 64) :=
    fun b => by
      rw [he8 b]
      exact (v_cmpi _ 2#5 128#12 (by decide)).trans (congrArg (Poly.cmpf · _)
        (((hp8 b).regs 2#5 (by decide)).symm.trans (hA8.get 2#5 _ rfl (by decide) b)))
  have hR : ∀ b, Rdy C b (T8 b) := fun b => by
    have q4 := (p48 b)
    have v3' : ∀ j, j < 4 → (T3 b).vregs.read (24#5 + BitVec.ofNat 5 j) =
        (C.E b).mem.read128 (0x1000400#64 + BitVec.ofNat 64 (16 * j)) := fun j hj => by
      rw [v3 b j hj, ← rod_E hI2 b (himg b) j hj]
    have v4' : ∀ j, j < 3 → (T4 b).vregs.read (28#5 + BitVec.ofNat 5 j) =
        (C.E b).mem.read128 (C.P.data + BitVec.ofNat 64 (16 * j)) := fun j hj => by
      rw [v4 b j hj, data_E hI3 b _ (by omega)]
    have r := rod_val
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q4.vregs _ (by decide), (hp4 b).vregs _ (by decide)]
      have := v3' 0 (by omega); simp only [Nat.mul_zero] at this
      exact this.trans (rod_v _ (himg b) 0 (by omega) _ r.1)
    · rw [q4.vregs _ (by decide), (hp4 b).vregs _ (by decide)]
      exact (v3' 2 (by omega)).trans (rod_v _ (himg b) 2 (by omega) _ r.2.1)
    · rw [q4.vregs _ (by decide), (hp4 b).vregs _ (by decide)]
      exact (v3' 3 (by omega)).trans (rod_v _ (himg b) 3 (by omega) _ r.2.2)
    · rw [q4.vregs _ (by decide)]
      have := v4' 0 (by omega); simp only [Nat.mul_zero] at this
      simpa using this
    · rw [q4.vregs _ (by decide)]
      exact v4' 1 (by omega)
    · rw [q4.vregs _ (by decide)]
      exact v4' 2 (by omega)
    · rw [(hp8 b).regs _ (by decide), (hp7 b).regs _ (by decide), (hp6 b).regs _ (by decide),
        blk_r (by decide) (he5 b)]
      rfl
    · unfold HSs
      rw [(hp8 b).regs _ (by decide), (hp7 b).regs _ (by decide), (hp6 b).regs _ (by decide),
        (hp8 b).regs _ (by decide), (hp7 b).regs _ (by decide), (hp6 b).regs _ (by decide),
        (hp8 b).regs _ (by decide), (hp7 b).regs _ (by decide), (hp6 b).regs _ (by decide),
        blk_r (by decide) (he5 b), blk_r (by decide) (he5 b), blk_r (by decide) (he5 b)]
      exact HS.zero
    · rw [(hp8 b).vregs _ (by decide), ins_d01 (he6 b) (he7 b), ((hp4 b).trans (hp5 b)).regs 4#5 (by decide),
        ((hp4 b).trans (hp5 b)).regs 2#5 (by decide), hA3.get 2#5 (BitVec.ofNat 64 C.P.n) rfl (by decide) b,
        hA3.get 4#5 (BitVec.ofNat 64 C.P.adLen) rfl (by decide) b,
        toNat_small _ (hE b).adLt, toNat_small C.P.n (by omega)]
    · rw [(p48 b).mem, (hp4 b).mem, (hp3 b).mem, (hp2 b).mem, (hp1 b).mem, hm b]
  by_cases hle : C.P.n ≤ 128
  · exact cbt 0x6c04 0x7afc .LE 0xef8#64 hI8 hpc8
      (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using hle)
      (fun T9 hI9 hp9 _ hpc9 => K128 T9 hI9 hpc9 (rv_args hA8 (fun b => (hp9 b).keep))
        (fun b => (hR b).keep (hp9 b)) hle)
  exact cbn 0x6c04 .LE 0xef8#64 hI8 hpc8
    (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simp; omega)
    (fun T9 hI9 hp9 _ hpc9 => Kbig T9 hI9 hpc9 (rv_args hA8 (fun b => (hp9 b).keep))
      (fun b => (hR b).keep (hp9 b)) (by omega))

end

end Q794O
end

section
/-!
# q794 open kernel: the Poly1305 key (block 0) and the AD hash

`rloop`: a ten-pass double-round loop (`subs x6, x6, #1; b.hi`). `keyBig`: the path for more than
128 bytes, from `0x1007c08` to the main loop at `0x1007cd0`.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- Four rows of a block. -/
def q4 (s : State) (a b c d : BitVec 5) : V4 :=
  (s.vregs.read a, s.vregs.read b, s.vregs.read c, s.vregs.read d)

/-- Block 0's initial rows. -/
def X0 (C : Ctx) (b : Bool) : V4 :=
  (constsV, (C.E b).mem.read128 C.P.data, (C.E b).mem.read128 (C.P.data + 16#64),
    (C.E b).mem.read128 (C.P.data + 32#64))

theorem X0_rows (C : Ctx) (b : Bool) : rows4 (X0 C b) = initState (key C b) 0#32 (nonce C b) :=
  rows_init _ _ (C.env b).ctr0

/-- `r` and `s` from the final rows of block 0. -/
theorem key_rs (C : Ctx) (b : Bool) :
    RR C b = clamp (Q794N.vadd (DR^[10] (X0 C b)).1 (X0 C b).1).toNat ∧
    SS C b = (Q794N.vadd (DR^[10] (X0 C b)).2.1 (X0 C b).2.1).toNat := by
  have := keygen_rows (X0 C b) (key C b) (nonce C b) (X0_rows C b)
  exact ⟨by unfold RR KG; rw [this.1], this.2⟩

theorem dist0 : Dist6 0#5 5#5 10#5 15#5 20#5 26#5 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

theorem dist2 : Dist6 2#5 7#5 12#5 17#5 6#5 26#5 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

theorem kstep0 {s t : State} (he : t = p6c20.foldl (fun s op => execInstPure op.instr s) s)
    (hr : s.vregs.read 26#5 = rol8V) : q4 t 0#5 5#5 10#5 15#5 = DR (q4 s 0#5 5#5 10#5 15#5) := by
  have e := fun j => blk_v (by decide) he j
  have k := kdr_eval dist0 (G.of s) hr
  rw [← p6c20_kdr] at k
  unfold q4 DR
  rw [e, e, e, e, k.1, k.2.1, k.2.2.1, k.2.2.2.1]
  rfl

theorem kstep2 {s t : State} (he : t = p7b3c.foldl (fun s op => execInstPure op.instr s) s)
    (hr : s.vregs.read 26#5 = rol8V) : q4 t 2#5 7#5 12#5 17#5 = DR (q4 s 2#5 7#5 12#5 17#5) := by
  have e := fun j (hj : j ∈ [2#5, 7#5, 12#5, 17#5]) =>
    (blk_v (by decide) he j).trans (slice_ok p7b3c (by decide) _ (G.of s) (G.of s) (fun _ _ => rfl) j hj)
  have k := kdr_eval dist2 (G.of s) hr
  rw [← p7b3c_slice] at k
  unfold q4 DR
  rw [e _ (by decide), e _ (by decide), e _ (by decide), e _ (by decide), k.1, k.2.1, k.2.2.1, k.2.2.2.1]
  rfl

theorem hx_key (C : Ctx) (b : Bool) (s : State) (V W : BitVec 128)
    (hV : V = Q794N.vadd (DR^[10] (X0 C b)).1 (X0 C b).1) (hW : W = Q794N.vadd (DR^[10] (X0 C b)).2.1 (X0 C b).2.1)
    (h16 : s.regs.read 16#5 = (getSimdLane (V &&& clampV) 64 0).truncate 64)
    (h17 : s.regs.read 17#5 = (getSimdLane (V &&& clampV) 64 1).truncate 64)
    (h27 : s.vregs.read 27#5 = W) (h15 : s.regs.read 15#5 = 1#64)
    (h31 : (s.vregs.read 31#5).toNat = C.P.adLen + 2 ^ 64 * C.P.n) : Hx C b s := by
  refine ⟨h15, ?_, ?_, h31⟩
  · rw [h16, h17, (key_rs C b).1, ← hV]; exact rk_of V
  · rw [h27, (key_rs C b).2, hW]

theorem ad_E (C : Ctx) (b : Bool) : readBytes (C.M1 b) C.P.ad C.P.adLen = readBytes (C.E b).mem C.P.ad C.P.adLen :=
  rb_congr fun i hi => (C.env b).w1.rd _ ((C.env b).adNotFrame _ (inbuf1 _ _ _ (C.env b).bAd hi))

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- A ten-pass loop: block `l` at `o`, then `subs x6, x6, #1; b.hi o`. -/
theorem rloop (o : Nat) (l : List Op) (off : BitVec 64) (Φ : Nat → Bool → State → Prop)
    (hok : l.all Op.ok = true) (hdl : DecOk o l) (hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x7fe0)
    (h4 : o % 4 = 0) (hD : Scratch (l.flatMap Op.dst)) (h6 : (6#5 : BitVec 5) ∉ l.flatMap Op.dst)
    (hds : decode (word (o + 4 * l.length)) = some (Op.subsi 6#5 6#5 1#12).instr)
    (hks : InK (o + 4 * l.length))
    (hdb : decode (word (o + 4 * l.length + 4)) = some (.bCond .HI off)) (hkb : InK (o + 4 * l.length + 4))
    (ht : pcOf (o + 4 * l.length + 4) + off = pcOf o)
    (hstep : ∀ j b s t u, Φ (j + 1) b s → t = l.foldl (fun s op => execInstPure op.instr s) s →
      Pure (l.flatMap Op.dst) (l.flatMap Op.vdst) s t → Pure [6#5] [] t u → Φ j b u)
    (hK : ∀ T, I C T → (∀ b, (T b).pc = pcOf (o + 4 * l.length + 8)) → (∀ b, Φ 0 b (T b)) →
      Reach k C.E T Q) :
    ∀ j S, I C S → (∀ b, (S b).pc = pcOf o) → (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 j) →
      (∀ b, Φ j b (S b)) → 1 ≤ j → j ≤ 10 → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc h6S hΦ h1 hle
  refine cblk l o hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_) hok hdl hr h4 hD
  refine cop (.subsi 6#5 6#5 1#12) _ hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_) rfl hds hks (by decide)
  have x6 : ∀ b, (T1 b).regs.read 6#5 = BitVec.ofNat 64 (j + 1) := fun b => ((hp1 b).regs 6#5 h6).trans (h6S b)
  have ps : ∀ b, (T2 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he2 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))
  have v6 : ∀ b, (T2 b).regs.read 6#5 = BitVec.ofNat 64 j := fun b => by
    rw [he2 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x6 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have hpc2' : ∀ b, (T2 b).pc = pcOf (o + 4 * l.length + 4) := hpc2
  by_cases hj : 1 ≤ j
  · refine cbt (o + 4 * l.length + 4) o .HI off hI2 hpc2'
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T3 hI3 hp3 _ hpc3 => ih T3 hI3 hpc3 (fun b => ((hp3 b).regs 6#5 (by simp)).trans (v6 b))
        (fun b => hstep j b _ _ _ (hΦ b) (he1 b) (hp1 b) (((hp2 b).trans (hp3 b)).mono (by decide) (by decide)))
        hj (by omega)) hdb hkb ht
  · obtain rfl : j = 0 := by omega
    refine cbn (o + 4 * l.length + 4) .HI off hI2 hpc2'
      (fun b => by rw [ps b, hi_imm _ _ (by omega) (by decide)]; decide)
      (fun T3 hI3 hp3 _ hpc3 => hK T3 hI3 hpc3
        (fun b => hstep 0 b _ _ _ (hΦ b) (he1 b) (hp1 b) (((hp2 b).trans (hp3 b)).mono (by decide) (by decide))))
      hdb hkb

end

end Q794O
end

section
/-!
# q794 open kernel: the path for more than 128 bytes, to the main loop (`0x1007c08`-`0x1007cd0`)
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- At the main loop (and `open_tail`): `w` bytes done, the hash at `x3 = inp + w`. -/
structure AtM (C : Ctx) (w : Nat) (S : Bool → State) : Prop where
  inv : I C S
  x0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w
  x1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w
  x2 : ∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w)
  x3 : ∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 w
  x5 : ∀ b, (S b).regs.read 5#5 = C.P.data
  hx : ∀ b, Hx C b (S b)
  hs : ∀ b, HSs (Acc C b (w / 16)) (S b)
  fr : ∀ b, Fresh C b w (S b).mem
  w16 : w % 16 = 0
  wn : w ≤ C.P.n

theorem p6c08_q4 (g : G) : ((run p6c08 g).v 0#5, (run p6c08 g).v 5#5, (run p6c08 g).v 10#5, (run p6c08 g).v 15#5) =
    (g.v 24#5, g.v 28#5, g.v 29#5, g.v 30#5) := by
  simp only [run, p6c08, List.foldl_cons, List.foldl_nil, ev_vorr, G.wv_v]
  simp (config := {decide := true}) only [if_true, if_false, BitVec.or_self]

theorem p6cb0_run (g : G) :
    (run p6cb0 g).r 16#5 = (getSimdLane (Q794N.vadd (g.v 0#5) (g.v 24#5) &&& g.v 27#5) 64 0).truncate 64 ∧
    (run p6cb0 g).r 17#5 = (getSimdLane (Q794N.vadd (g.v 0#5) (g.v 24#5) &&& g.v 27#5) 64 1).truncate 64 ∧
    (run p6cb0 g).v 27#5 = Q794N.vadd (g.v 5#5) (g.v 28#5) := by
  simp only [run, p6cb0, List.foldl_cons, List.foldl_nil, ev_vorr, ev_vadd, ev_vand, ev_umov0, ev_umov1,
    G.wv_v, G.wr_r, G.wr_v, G.wv_r]
  simp (config := {decide := true}) only [if_true, if_false, BitVec.or_self, and_self]
theorem fresh0 (C : Ctx) (b : Bool) : Fresh C b 0 (C.M1 b) := fun i _ hi =>
  (C.env b).w1.rd _ ((C.env b).inpNotFrame _ (inbuf1 _ _ _ (C.env b).bInp hi))

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- The path for more than 128 bytes: block 0, the AD, then the main loop. -/
theorem keyBig {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x6c08) (hA : Args C S)
    (hR : ∀ b, Rdy C b (S b))
    (KM : ∀ T, (∀ b, (T b).pc = pcOf 0x6cd0) → AtM C 0 T → Reach k C.E T Q) : Reach k C.E S Q := by
  have hE := C.env
  refine cblk p6c08 0x6c08 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_) (hdl := p6c08_dec)
  rw [p6c08_len] at hpc1
  refine cop (.movz 6#5 10#16) 0x6c18 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cblk p6c1c 0x6c1c hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p6c1c_dec)
  rw [p6c1c_len] at hpc3
  let Φ : Nat → Bool → State → Prop := fun j b s =>
    q4 s 0#5 5#5 10#5 15#5 = DR^[10 - j] (X0 C b) ∧ Rdy C b s ∧ j ≤ 10 ∧
      ∀ i ∈ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5], s.regs.read i = argsF C i
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  refine rloop (k := k) (Q := Q) (C := C) 0x6c20 p6c20 0xffffffffffffff74#64 Φ (by decide) p6c20_dec (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    ?_ ?_ 10 T3 hI3 hpc3 (fun b => ?_) (fun b => ?_) (by omega) (by omega)
  · intro j b s t u hΦ he hp hp6
    obtain ⟨q, r, hj, a⟩ := hΦ
    refine ⟨?_, r.keep (hp.trans hp6), by omega, fun i hi => ?_⟩
    · have e1 : q4 u 0#5 5#5 10#5 15#5 = q4 t 0#5 5#5 10#5 15#5 := by
        unfold q4; rw [hp6.vregs _ (by decide), hp6.vregs _ (by decide), hp6.vregs _ (by decide),
          hp6.vregs _ (by decide)]
      rw [e1, kstep0 he r.v26, q, show 10 - j = (10 - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    · rw [(hp.trans hp6).regs i (by revert i hi; decide)]; exact a i hi
  · intro T4 hI4 hpc4 hΦ4
    refine cblk p6cb0 0x6cb0 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_) (hdl := p6cb0_dec)
    rw [p6cb0_len] at hpc5
    have hx5 : ∀ b, Hx C b (T5 b) := fun b => by
      obtain ⟨q, r, -, -⟩ := hΦ4 b
      have ev := p6cb0_run (G.of (T4 b))
      simp only [G.of_v] at ev
      rw [r.v24, r.v27, r.v28] at ev
      have q' := congrArg (fun x : V4 => x.1) q
      have q'' := congrArg (fun x : V4 => x.2.1) q
      simp only [q4, Nat.sub_zero] at q' q''
      rw [q', q''] at ev
      refine hx_key C b (T5 b) _ _ rfl rfl ?_ ?_ ?_ ?_ ?_
      · rw [blk_r (by decide) (he5 b)]; exact ev.1
      · rw [blk_r (by decide) (he5 b)]; exact ev.2.1
      · rw [blk_v (by decide) (he5 b)]; exact ev.2.2
      · rw [(hp5 b).regs _ (by decide)]; exact r.x15
      · rw [(hp5 b).vregs _ (by decide)]; exact r.v31
    refine cbl 0x6cc8 0x5900 0xffffffffffffec38#64 hI5 hpc5 (fun T6 hI6 hp6 x30 hpc6 => ?_)
    have p46 := fun b => (hp5 b).trans (hp6 b)
    have hA6 : Args C T6 := fun b i hi => ((p46 b).regs i (by revert i hi; decide)).trans ((hΦ4 b).2.2.2 i hi)
    refine helper (pcOf 0x6ccc) C.P.adLen C.P.ad (fun _ => 0) hI6 hpc6 (hA6.get 3#5 _ rfl)
      (hA6.get 4#5 _ rfl) x30 (fun b i hi => (hE b).rdAd _ (inbuf1 _ _ _ (hE b).bAd hi)) (hE false).adLt
      (fun b => by rw [(p46 b).mem, (hΦ4 b).2.1.mem]; exact ad_E C b)
      (fun b => (hΦ4 b).2.1.hs.keep (p46 b).keep) (fun b => (hx5 b).keep (hp6 b).keep)
      (fun T7 hI7 hp7 hpc7 hH7 => ?_)
    refine cop (.mov 3#5 1#5) 0x6ccc hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
    have p78 := fun b => (hp7 b).trans (hp8 b)
    have p48 := fun b => (p46 b).trans (p78 b)
    have hA8 : RV T8 [0#5, 1#5, 2#5, 5#5] (argsF C) := fun b i hi =>
      ((p48 b).regs i (by revert i hi; decide)).trans ((hΦ4 b).2.2.2 i (by revert i hi; decide))
    refine KM T8 hpc8 ⟨hI8, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => hA8.get 5#5 _ rfl (by decide) b,
      fun b => (hx5 b).keep ((hp6 b).trans (p78 b)).keep,
      fun b => by rw [Nat.zero_div, Acc_zero]; exact (hH7 b).keep (hp8 b).keep, fun b => ?_,
      rfl, Nat.zero_le _⟩
    · rw [hA8.get 0#5 C.P.out rfl (by decide) b]; simp
    · rw [hA8.get 1#5 C.P.inp rfl (by decide) b]; simp
    · rw [hA8.get 2#5 (BitVec.ofNat 64 C.P.n) rfl (by decide) b]; simp
    · rw [he8 b, v_mov _ 3#5 1#5 (by decide) (by decide), (hp7 b).regs 1#5 (by decide),
        hA6.get 1#5 C.P.inp rfl (by decide) b]; simp
    · rw [(p48 b).mem, (hΦ4 b).2.1.mem]; exact fresh0 C b
  · rw [(hp3 b).regs 6#5 (by decide), he2 b]; exact v_movz _ 6#5 10#16 (by decide)
  · have r : Rdy C b (T3 b) := (hR b).keep (p13 b)
    refine ⟨?_, r, by omega, fun i hi => ((p13 b).regs i (by revert i hi; decide)).trans (hA b i hi)⟩
    have ev := p6c08_q4 (G.of (S b))
    simp only [G.of_v] at ev
    unfold q4 X0
    rw [(hp3 b).vregs _ (by decide), (hp3 b).vregs _ (by decide), (hp3 b).vregs _ (by decide),
      (hp3 b).vregs _ (by decide), (hp2 b).vregs _ (by decide), (hp2 b).vregs _ (by decide),
      (hp2 b).vregs _ (by decide), (hp2 b).vregs _ (by decide), blk_v (by decide) (he1 b),
      blk_v (by decide) (he1 b), blk_v (by decide) (he1 b), blk_v (by decide) (he1 b), ev,
      (hR b).v24, (hR b).v28, (hR b).v29, (hR b).v30]
    rfl

end

end Q794O
end

section
/-!
# q794 open kernel: hashing ciphertext blocks

`hblk`: `ldp x11, x12, [x3], #16` and the Poly1305 block, on the hash state. `hloop`: the loop
`cbz x4, out; ldp; PB; sub x4, x4, #1; b loop`. `fresh_store`: a store behind the hash keeps the
rest of the input fresh.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem acc_succ (C : Ctx) (b : Bool) (q : Nat) :
    Acc C b (q + 1) = accumulate (RR C b) (Acc C b q)
      (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (16 * q)) 16) := by
  unfold Acc; rw [accumulate_blocks]

theorem acc_step (C : Ctx) (b : Bool) (q : Nat) :
    Acc C b (q + 1) = RR C b * (Acc C b q +
      leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (16 * q)) 16) + 2 ^ 128) % p1305 := by
  rw [acc_succ, acc16 _ _ _ (Poly.len_rb _ _ _)]

theorem ofNat_inj64 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact this

/-- A store of `len` bytes at `out + w` keeps the input from `w + len` on. -/
theorem fresh_store (C : Ctx) (b : Bool) (w len : Nat) {m m' : Memory} (hf : Fresh C b w m)
    (hw : Wrote (InSeg (C.P.out + BitVec.ofNat 64 w) len) m m') (hwn : w + len ≤ C.P.n) :
    Fresh C b (w + len) m' := by
  have hE := C.env b
  have hn := hE.nLt
  intro i hi hin
  rw [hw.rd _ ?_]
  · exact hf i (by omega) hin
  rintro ⟨j, hj, e⟩
  rw [ofs] at e
  rcases hE.io with h | h
  · rw [h] at e
    have e2 : BitVec.ofNat 64 i = BitVec.ofNat 64 (w + j) := by
      have := congrArg (fun x => x - C.P.inp) e
      simpa using this
    exact absurd (ofNat_inj64 _ _ (by omega) (by omega) e2) (by omega)
  · exact h _ (by rw [e]; exact inbuf1 _ _ _ hE.bOut (by omega)) (inbuf1 _ _ _ hE.bInp hin)

theorem rd_inp (C : Ctx) (b : Bool) (x : Nat) (len : Nat) (hx : x + len ≤ C.P.n) :
    ∀ i, i < len → IsReadable (C.E b).mem (C.P.inp + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := fun i hi => by
  rw [ofs]; exact (C.env b).rdInp _ (inbuf1 _ _ _ (C.env b).bInp (by omega))

theorem pb_len : PB.length = 29 := rfl

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `ldp x11, x12, [x3], #16` at `o`, then the Poly1305 block: block `q` of the ciphertext. -/
theorem hblk (o q w : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h3 : ∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) (hq : 16 * q + 16 ≤ C.P.n)
    (hw : w ≤ 16 * q) (hf : ∀ b, Fresh C b w (S b).mem) (hH : ∀ b, HSs (Acc C b q) (S b))
    (hx : ∀ b, Hx C b (S b))
    (hd1 : decode (word o) = some (.ldp .W64 false (.gpr 11#5) (.gpr 12#5) (.PostIndex (.gpr 3#5) 0x10#64)))
    (hk1 : InK o) (hd2 : DecOk (o + 4) PB) (hr : 0x5900 ≤ o + 4 ∧ o + 4 + 4 * PB.length ≤ 0x7fe0)
    (h4 : (o + 4) % 4 = 0)
    (K : ∀ T, I C T → (∀ b, Pure ([3#5, 11#5, 12#5] ++ PB.flatMap Op.dst) ([] ++ PB.flatMap Op.vdst) (S b) (T b)) →
      (∀ b, (T b).pc = pcOf (o + 120)) →
      (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * (q + 1))) →
      (∀ b, HSs (Acc C b (q + 1)) (T b)) → Reach k C.E T Q) : Reach k C.E S Q := by
  have hE := C.env
  refine cldp_post o 11#5 12#5 3#5 0x10#64 (C.P.inp + BitVec.ofNat 64 (16 * q)) hI hpc h3
    (fun b => rd_inp C b _ 16 hq) (fun T1 hI1 hp1 e3 e11 e12 hpc1 => ?_) hd1 hk1
  refine cblk PB (o + 4) hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_) (by decide) hd2 hr h4 (by decide)
  refine K T2 hI2 (fun b => (hp1 b).trans (hp2 b)) (fun b => by rw [hpc2 b, pb_len]) (fun b => ?_) (fun b => ?_)
  · rw [(hp2 b).regs 3#5 (by decide), e3 b, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs]
    congr 2
  · rw [acc_succ]
    refine hs_pb (he2 b) _ _ _ (Poly.len_rb _ _ _) ?_ ((hx b).keep (hp1 b).keep).x15
      ((hx b).keep (hp1 b).keep).rk ((hH b).keep (hp1 b).keep)
    rw [e11 b, e12 b, le_pair, (hf b).rb _ 16 hw hq]

/-- The hash loop `cbz x4, oe; ldp x11, x12, [x3], #16; PB; sub x4, x4, #1; b o` at `o`. -/
theorem hloop (o oe : Nat) (offz offb : BitVec 64) (w Q' : Nat) (hQ : 16 * Q' ≤ C.P.n)
    (hdz : decode (word o) = some (.cbz .W64 false (.gpr 4#5) offz)) (hkz : InK o)
    (htz : pcOf o + offz = pcOf oe)
    (hd1 : decode (word (o + 4)) = some (.ldp .W64 false (.gpr 11#5) (.gpr 12#5) (.PostIndex (.gpr 3#5) 0x10#64)))
    (hk1 : InK (o + 4)) (hd2 : DecOk (o + 8) PB) (hr : 0x5900 ≤ o + 8 ∧ o + 8 + 4 * PB.length ≤ 0x7fe0)
    (h4 : (o + 8) % 4 = 0)
    (hds : decode (word (o + 124)) = some (Op.subi 4#5 4#5 1#12).instr) (hks : InK (o + 124))
    (hdb : decode (word (o + 128)) = some (.b offb)) (hkb : InK (o + 128)) (htb : pcOf (o + 128) + offb = pcOf o) :
    ∀ c q (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf o) →
      (∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 c) →
      (∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) → q + c = Q' → w ≤ 16 * q →
      (∀ b, Fresh C b w (S b).mem) → (∀ b, HSs (Acc C b q) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure HK [] (S b) (T b)) → (∀ b, (T b).pc = pcOf oe) →
        (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Q')) →
        (∀ b, HSs (Acc C b Q') (T b)) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  intro c
  induction c with
  | zero =>
    intro q S hI hpc h4' h3 hqc _ _ hH _ K
    refine ccbt o oe false 4#5 offz _ hI hpc h4' rfl (fun T1 hI1 hp1 _ hpc1 => ?_) hdz hkz htz
    refine K T1 hI1 (fun b => (hp1 b).mono (by decide) (by decide)) hpc1
      (fun b => ((hp1 b).regs 3#5 (by decide)).trans (by rw [h3 b, show q = Q' by omega]))
      (fun b => by rw [show Q' = q by omega]; exact (hH b).keep (hp1 b).keep)
  | succ c ih =>
    intro q S hI hpc h4' h3 hqc hwq hf hH hx K
    refine ccbn o false 4#5 offz _ hI hpc h4' (by rw [ofNat_beq0 _ (by omega)]; simp) (fun T1 hI1 hp1 _ hpc1 => ?_)
      hdz hkz
    refine hblk (o + 4) q w hI1 hpc1 (fun b => ((hp1 b).regs 3#5 (by decide)).trans (h3 b)) (by omega) hwq
      (fun b => by rw [(hp1 b).mem]; exact hf b) (fun b => (hH b).keep (hp1 b).keep) (fun b => (hx b).keep (hp1 b).keep)
      hd1 hk1 hd2 hr h4 (fun T2 hI2 hp2 hpc2 e3 hH2 => ?_)
    refine cop (.subi 4#5 4#5 1#12) (o + 124) hI2 (by rw [show o + 124 = o + 4 + 120 by omega]; exact hpc2)
      (fun T3 hI3 hp3 hpc3 he3 => ?_) rfl hds hks (by decide)
    refine cb (o + 128) o offb hI3 hpc3 (fun T4 hI4 hp4 _ hpc4 => ?_) hdb hkb htb
    have p14 := fun b => (((hp1 b).trans (hp2 b)).trans (hp3 b)).trans (hp4 b)
    refine ih (q + 1) T4 hI4 hpc4 (fun b => ?_) (fun b => ((hp4 b).regs 3#5 (by decide)).trans
        (((hp3 b).regs 3#5 (by decide)).trans (e3 b))) (by omega) (by omega)
      (fun b => by rw [(p14 b).mem]; exact hf b) (fun b => (hH2 b).keep ((hp3 b).trans (hp4 b)).keep)
      (fun b => (hx b).keep (p14 b).keep)
      (fun T hT hpT hpcT h3T hHT => K T hT (fun b => ((p14 b).trans (hpT b)).mono (by decide) (by decide)) hpcT h3T hHT)
    rw [(hp4 b).regs 4#5 (by decide), he3 b, v_subi _ 4#5 4#5 1#12 (by decide) (by decide),
      ((hp1 b).trans (hp2 b)).regs 4#5 (by decide), h4' b, ofNat_sub1 _ (by omega) (by omega)]
    rfl

end

end Q794O
end

section
/-!
# q794 open kernel: the 16-byte store loop (`0x1007940`) and the last partial block (`0x1007968`)
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- At the 16-byte store loop: `w` bytes stored, every full block hashed. -/
structure AtS (C : Ctx) (w : Nat) (S : Bool → State) : Prop where
  inv : I C S
  x0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w
  x1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w
  x2 : ∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w)
  x5 : ∀ b, (S b).regs.read 5#5 = C.P.data
  hx : ∀ b, Hx C b (S b)
  hs : ∀ b, HSs (Acc C b (C.P.n / 16)) (S b)
  fr : ∀ b, Fresh C b w (S b).mem
  w16 : w % 16 = 0
  wn : w ≤ C.P.n

/-- The padded ciphertext. -/
theorem acc_ct (C : Ctx) (b : Bool) :
    accumulate (RR C b) (A0 C b) (readBytes (C.E b).mem C.P.inp C.P.n ++ pad16 (readBytes (C.E b).mem C.P.inp C.P.n)) =
      if C.P.n % 16 = 0 then Acc C b (C.P.n / 16)
      else RR C b * (Acc C b (C.P.n / 16) + leBytesToNum (readBytes (C.E b).mem
        (C.P.inp + BitVec.ofNat 64 (16 * (C.P.n / 16))) (C.P.n % 16)) + 2 ^ 128) % p1305 := by
  have e := acc_pad (RR C b) (A0 C b) (C.E b).mem C.P.inp (C.P.n / 16) (C.P.n % 16) (Nat.mod_lt _ (by omega))
  rw [show 16 * (C.P.n / 16) + C.P.n % 16 = C.P.n by omega] at e
  unfold Acc
  rw [e]

theorem vnot_eq (s : State) : execInstPure (Op.vnot 22#5 20#5).instr s =
    (s.writeVReg128 22#5 (~~~ s.readVReg128 20#5)).advancePC := by
  simp [Op.instr, execInstPure]

theorem vnot_v {s t : State} (he : t = [Op.vnot 22#5 20#5].foldl (fun s op => execInstPure op.instr s) s) :
    t.vregs.read 22#5 = ~~~ s.vregs.read 20#5 := by
  subst he
  simp only [List.foldl_cons, List.foldl_nil, vnot_eq]
  simp [CpuState.writeVReg128, CpuState.advancePC, VRegFile.read, VRegFile.write, CpuState.readVReg128]

theorem ext_21 {s t : State} (he : t = [Op.ext 21#5 22#5 21#5 15#4].foldl (fun s op => execInstPure op.instr s) s) :
    (t.vregs.read 21#5).toNat = (s.vregs.read 21#5).toNat % 2 ^ 120 * 256 + (s.vregs.read 22#5).toNat / 2 ^ 120 := by
  rw [blk_v (by decide) he]
  simp only [run, List.foldl, Op.ev, G.wv_v, if_true]
  exact ext15_val _ _

theorem dec1 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 (x + 1) + 0xffffffffffffffff#64 = a + BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- The store loop at `0x1007940`. -/
theorem sloop (Kt : ∀ w T, AtS C w T → (∀ b, (T b).pc = pcOf 0x7968) → C.P.n - w < 16 → Reach k C.E T Q) :
    ∀ m w S, C.P.n - w = m → AtS C w S → (∀ b, (S b).pc = pcOf 0x7940) → Reach k C.E S Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w S hm A hpc
  have hE := C.env
  have hn := nlt C
  refine cop (.cmpi 2#5 16#12) 0x7940 A.inv hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
  have ps : ∀ b, (T1 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((16#12).zeroExtend 64) :=
    fun b => by rw [he1 b]; exact (v_cmpi _ 2#5 16#12 (by decide)).trans (congrArg (Poly.cmpf · _) (A.x2 b))
  by_cases hlt : C.P.n - w < 16
  · refine cbt 0x7944 0x7968 .LT 0x24#64 hI1 hpc1
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T2 hI2 hp2 _ hpc2 => Kt w T2 ?_ hpc2 hlt)
    have p := fun b => (hp1 b).trans (hp2 b)
    exact ⟨hI2, fun b => ((p b).regs _ (by decide)).trans (A.x0 b), fun b => ((p b).regs _ (by decide)).trans (A.x1 b),
      fun b => ((p b).regs _ (by decide)).trans (A.x2 b), fun b => ((p b).regs _ (by decide)).trans (A.x5 b),
      fun b => (A.hx b).keep (p b).keep, fun b => (A.hs b).keep (p b).keep, fun b => by rw [(p b).mem]; exact A.fr b,
      A.w16, A.wn⟩
  refine cbn 0x7944 .LT 0x24#64 hI1 hpc1
    (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
    (fun T2 hI2 hp2 _ hpc2 => ?_)
  have p2 := fun b => (hp1 b).trans (hp2 b)
  refine cld1 0x7948 1 0#2 1#5 20#5 31#5 true (C.P.inp + BitVec.ofNat 64 w) hI2 hpc2
    (fun b => ((p2 b).regs _ (by decide)).trans (A.x1 b)) (fun b => rd_inp C b w 16 (by omega))
    (fun T3 hI3 hp3 e3 _ hpc3 => ?_)
  refine cblk p794c 0x794c hI3 hpc3 (fun T4 hI4 hp4 hpc4 _ => ?_) (hdl := p794c_dec)
  rw [p794c_len] at hpc4
  have p4 := fun b => ((p2 b).trans (hp3 b)).trans (hp4 b)
  refine cst1 0x7950 1 0#2 0#5 20#5 (C.P.out + BitVec.ofNat 64 w) hI4 hpc4
    (fun b => ((p4 b).regs _ (by decide)).trans (A.x0 b))
    (fun i hi => inbuf_add _ _ _ _ (hE false).bOut (by omega)) (fun T5 hI5 hk5 e5 hw5 hpc5 => ?_)
  refine cblk p7954 0x7954 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p7954_dec)
  rw [p7954_len] at hpc6
  refine cop (.subi 2#5 2#5 16#12) 0x7960 hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  refine cb 0x7964 0x7940 0xffffffffffffffdc#64 hI7 hpc7 (fun T8 hI8 hp8 _ hpc8 => ?_)
  have p68 := fun b => ((hp6 b).trans (hp7 b)).trans (hp8 b)
  have k8 := fun b => ((p4 b).keep.trans (hk5 b)).trans (p68 b).keep
  have hw16 := A.w16
  refine ih (C.P.n - (w + 16)) (by omega) (w + 16) T8 rfl ⟨hI8, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ((k8 b).regs _ (by decide)).trans (A.x5 b), fun b => (A.hx b).keep (k8 b),
    fun b => (A.hs b).keep (k8 b), fun b => ?_, by omega, by omega⟩ hpc8
  · rw [(p68 b).regs _ (by decide), e5 b, add_ofNat2]
  · rw [(p68 b).regs _ (by decide), (hk5 b).regs _ (by decide), (hp4 b).regs _ (by decide), e3 b, if_pos rfl,
      add_ofNat2]
  · rw [(hp8 b).regs _ (by decide), he7 b, v_subi _ 2#5 2#5 16#12 (by decide) (by decide),
      (hp6 b).regs _ (by decide), (hk5 b).regs _ (by decide), (p4 b).regs _ (by decide), A.x2 b,
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1
  · rw [(p68 b).mem]
    refine fresh_store C b w 16 ?_ (hw5 b) (by omega)
    rw [(p4 b).mem]; exact A.fr b

end

end Q794O
end

section
/-!
# q794 open kernel: the last partial block (`0x1007968`): gather, hash, decrypt bytewise
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem allOnes_top : (~~~(0#128 : BitVec 128)).toNat / 2 ^ 120 = 255 := by decide

theorem mask_step (a : Nat) (ha : a < 16) :
    (2 ^ (8 * a) - 1) % 2 ^ 120 * 256 + 255 = 2 ^ (8 * (a + 1)) - 1 := by
  have h1 : 2 ^ (8 * (a + 1)) = 2 ^ (8 * a) * 256 := by rw [show 8 * (a + 1) = 8 * a + 8 by omega, Nat.pow_add]
  have h2 : 1 ≤ 2 ^ (8 * a) := Nat.one_le_two_pow
  by_cases h15 : a = 15
  · subst h15; decide
  have h3 : 2 ^ (8 * a) ≤ 2 ^ 112 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (by omega), h1]
  omega


theorem ev_veor (d n m : BitVec 5) (g : G) : (Op.veor d n m).ev g = g.wv d (g.v n ^^^ g.v m) := rfl

theorem p796c_v {s t : State}
    (he : t = [Op.veor 20#5 20#5 20#5, Op.veor 21#5 21#5 21#5].foldl (fun s op => execInstPure op.instr s) s) :
    t.vregs.read 20#5 = 0#128 ∧ t.vregs.read 21#5 = 0#128 := by
  rw [blk_v (by decide) he, blk_v (by decide) he]
  simp only [run, List.foldl_cons, List.foldl_nil, ev_veor, G.wv_v]
  simp (config := {decide := true}) only [if_true, if_false, BitVec.xor_self, and_self]

theorem vand_mask (x y : BitVec 128) (a : Nat) (hx : x.toNat < 2 ^ a) (hy : y.toNat = 2 ^ a - 1) :
    (x &&& y).toNat = x.toNat := by
  rw [BitVec.toNat_and, hy, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem vand_v {s t : State} (he : t = [Op.vand 20#5 20#5 21#5].foldl (fun s op => execInstPure op.instr s) s) :
    t.vregs.read 20#5 = s.vregs.read 20#5 &&& s.vregs.read 21#5 := by
  rw [blk_v (by decide) he]
  simp only [run, List.foldl_cons, List.foldl_nil, ev_vand, G.wv_v]
  simp (config := {decide := true}) only [if_true, if_false]
  rfl

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- The gather loop at `0x1007980`: `x2 = j` bytes left, `x7` one past the next byte. -/
theorem gloop (w t : Nat) (ht : w + t = C.P.n) (ht16 : t < 16) :
    ∀ j (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x7980) → (∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 j) →
      (∀ b, (S b).regs.read 7#5 = C.P.inp + BitVec.ofNat 64 (w + j)) → 1 ≤ j → j ≤ t →
      (∀ b, Fresh C b w (S b).mem) →
      (∀ b, ((S b).vregs.read 20#5).toNat = leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (w + j)) (t - j))) →
      (∀ b, ((S b).vregs.read 21#5).toNat = 2 ^ (8 * (t - j)) - 1) → (∀ b, (S b).vregs.read 22#5 = ~~~0#128) →
      (∀ T, I C T → (∀ b, Pure [7#5, 11#5, 2#5] [20#5, 21#5] (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x7998) →
        (∀ b, ((T b).vregs.read 20#5).toNat = leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 w) t)) →
        (∀ b, ((T b).vregs.read 21#5).toNat = 2 ^ (8 * t) - 1) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  have hE := C.env
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc h2 h7 h1 hjt hf h20 h21 h22 K
  refine cblk p7980 0x7980 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_) (hdl := p7980_dec)
  rw [p7980_len] at hpc1
  refine cldrb_pre 0x7984 11#5 7#5 0xffffffffffffffff#64 (C.P.inp + BitVec.ofNat 64 (w + j)) hI1 hpc1
    (fun b => by rw [(hp1 b).regs 7#5 (by decide), h7 b, show w + (j + 1) = w + j + 1 by omega, dec1])
    (fun b => hE b |>.rdInp _ (inbuf1 _ _ _ (hE b).bInp (by omega))) (fun T2 hI2 hp2 e7 e11 hpc2 => ?_)
  refine cblk [Op.ins 20#5 11#5 1#5] 0x7988 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  refine cblk [Op.ext 21#5 22#5 21#5 15#4] 0x798c hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  refine cop (.subsi 2#5 2#5 1#12) 0x7990 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  have p15 := fun b => ((((hp1 b).trans (hp2 b)).trans (hp3 b)).trans (hp4 b)).trans (hp5 b)
  have x2 : ∀ b, (T4 b).regs.read 2#5 = BitVec.ofNat 64 (j + 1) := fun b =>
    ((((hp1 b).trans (hp2 b)).trans (hp3 b)).trans (hp4 b)).regs 2#5 (by decide) |>.trans (h2 b)
  have ps : ∀ b, (T5 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he5 b]; exact (v_subsi _ 2#5 2#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x2 b))
  have v2 : ∀ b, (T5 b).regs.read 2#5 = BitVec.ofNat 64 j := fun b => by
    rw [he5 b]
    exact (v_subsi _ 2#5 2#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x2 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v7 : ∀ b, (T5 b).regs.read 7#5 = C.P.inp + BitVec.ofNat 64 (w + j) := fun b =>
    ((((hp3 b).trans (hp4 b)).trans (hp5 b)).regs 7#5 (by decide)).trans (e7 b)
  have v20 : ∀ b, ((T5 b).vregs.read 20#5).toNat =
      leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (w + j)) (t - j)) := fun b => by
    have hX := le_rb_lt (C.E b).mem (C.P.inp + BitVec.ofNat 64 (w + (j + 1))) (t - (j + 1))
    have hX' : 2 ^ (8 * (t - (j + 1))) ≤ 2 ^ 120 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [((hp4 b).trans (hp5 b)).vregs 20#5 (by decide), ins_b0 (he3 b), (hp2 b).vregs 20#5 (by decide),
      ext_20 (he1 b), h20 b, e11 b, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (a := leBytesToNum _) (by omega)]
    have e := le_cons_rb (C.E b).mem C.P.inp (w + j) (t - (j + 1))
    rw [show t - (j + 1) + 1 = t - j by omega, show w + j + 1 = w + (j + 1) by omega] at e
    rw [e, (hp1 b).mem, hf b (w + j) (by omega) (by omega)]
    have hb := ((C.E b).mem.read8 (C.P.inp + BitVec.ofNat 64 (w + j))).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
    rw [Nat.mod_eq_of_lt (a := ((C.E b).mem.read8 _).toNat) (by omega), Nat.mod_eq_of_lt hb]
    omega
  have v21 : ∀ b, ((T5 b).vregs.read 21#5).toNat = 2 ^ (8 * (t - j)) - 1 := fun b => by
    rw [(hp5 b).vregs 21#5 (by decide), ext_21 (he4 b), (hp3 b).vregs 21#5 (by decide),
      (hp3 b).vregs 22#5 (by decide), ((hp1 b).trans (hp2 b)).vregs 21#5 (by decide),
      ((hp1 b).trans (hp2 b)).vregs 22#5 (by decide), h21 b, h22 b, allOnes_top,
      show t - j = t - (j + 1) + 1 by omega]
    exact mask_step _ (by omega)
  by_cases hj : 1 ≤ j
  · refine cbt 0x7994 0x7980 .GT 0xffffffffffffffec#64 hI5 hpc5
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega) (fun T6 hI6 hp6 _ hpc6 => ?_)
    refine ih T6 hI6 hpc6 (fun b => ((hp6 b).regs 2#5 (by decide)).trans (v2 b))
      (fun b => ((hp6 b).regs 7#5 (by decide)).trans (v7 b)) hj (by omega)
      (fun b => by rw [((p15 b).trans (hp6 b)).mem]; exact hf b)
      (fun b => by rw [(hp6 b).vregs 20#5 (by decide)]; exact v20 b)
      (fun b => by rw [(hp6 b).vregs 21#5 (by decide)]; exact v21 b)
      (fun b => by rw [(hp6 b).vregs 22#5 (by decide), (p15 b).vregs 22#5 (by decide)]; exact h22 b)
      (fun T hT hpT hpcT h20T h21T => K T hT (fun b => (((p15 b).trans (hp6 b)).trans (hpT b)).mono
        (by decide) (by decide)) hpcT h20T h21T)
  · obtain rfl : j = 0 := by omega
    refine cbn 0x7994 .GT 0xffffffffffffffec#64 hI5 hpc5
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide) (fun T6 hI6 hp6 _ hpc6 => ?_)
    refine K T6 hI6 (fun b => ((p15 b).trans (hp6 b)).mono (by decide) (by decide)) hpc6 (fun b => ?_) (fun b => ?_)
    · rw [(hp6 b).vregs 20#5 (by decide), v20 b]; simp
    · rw [(hp6 b).vregs 21#5 (by decide), v21 b, Nat.sub_zero]

/-- The byte store loop at `0x1007a1c`: `x6 = j` bytes left, `x0` at byte `t - j` of the tail. -/
theorem bloop (w t : Nat) (ht : w + t ≤ C.P.n) :
    ∀ j (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x7a1c) → (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 j) →
      (∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + (t - j))) → 1 ≤ j → j ≤ t →
      (∀ T, I C T → (∀ b, Keep [11#5, 0#5, 6#5] [20#5] (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x7a30) →
        Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  have hE := C.env
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc h6 h0 h1 hjt K
  refine cblk p7a1c 0x7a1c hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p7a1c_dec)
  rw [p7a1c_len] at hpc1
  refine cstrb_post 0x7a20 11#5 0#5 1#64 (C.P.out + BitVec.ofNat 64 (w + (t - (j + 1)))) hI1 hpc1
    (fun b => ((hp1 b).regs 0#5 (by decide)).trans (h0 b)) (inbuf1 _ _ _ (hE false).bOut (by omega))
    (fun T2 hI2 hk2 e2 _ hpc2 => ?_)
  refine cblk p7a24 0x7a24 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p7a24_dec)
  rw [p7a24_len] at hpc3
  refine cop (.subsi 6#5 6#5 1#12) 0x7a28 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  have k14 := fun b => (((hp1 b).keep.trans (hk2 b)).trans (hp3 b).keep).trans (hp4 b).keep
  have x6 : ∀ b, (T3 b).regs.read 6#5 = BitVec.ofNat 64 (j + 1) := fun b =>
    ((((hp1 b).keep.trans (hk2 b)).trans (hp3 b).keep).regs 6#5 (by decide)).trans (h6 b)
  have ps : ∀ b, (T4 b).pstate = Poly.cmpf (BitVec.ofNat 64 (j + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he4 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))
  have v6 : ∀ b, (T4 b).regs.read 6#5 = BitVec.ofNat 64 j := fun b => by
    rw [he4 b]
    exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x6 b)).trans
      ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have v0 : ∀ b, (T4 b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + (t - j)) := fun b => by
    rw [(hp4 b).regs 0#5 (by decide), (hp3 b).regs 0#5 (by decide), e2 b,
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ofs]
    congr 2; omega
  by_cases hj : 1 ≤ j
  · refine cbt 0x7a2c 0x7a1c .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega) (fun T5 hI5 hp5 _ hpc5 => ?_)
    refine ih T5 hI5 hpc5 (fun b => ((hp5 b).regs 6#5 (by decide)).trans (v6 b))
      (fun b => ((hp5 b).regs 0#5 (by decide)).trans (v0 b)) hj (by omega)
      (fun T hT hkT hpcT => K T hT (fun b => (((k14 b).trans (hp5 b).keep).trans (hkT b)).mono
        (by decide) (by decide)) hpcT)
  · obtain rfl : j = 0 := by omega
    refine cbn 0x7a2c .GT 0xfffffffffffffff0#64 hI4 hpc4
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide) (fun T5 hI5 hp5 _ hpc5 => ?_)
    exact K T5 hI5 (fun b => ((k14 b).trans (hp5 b).keep).mono (by decide) (by decide)) hpc5

/-- The tag post-condition. -/
def TagPost (C : Ctx) (T : Bool → State) : Prop :=
  ∀ b, RetL C.A (C.E b) (T b) ∧ readBytes (T b).mem C.P.data 16 =
    aeadTag (key C b) (nonce C b) (aad C b) (readBytes (C.E b).mem C.P.inp C.P.n)

/-- `open_tail_16` at `0x1007968`, fewer than 16 bytes left, then the tag. -/
theorem t16 (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtS C w S) (hpc : ∀ b, (S b).pc = pcOf 0x7968) (hlt : C.P.n - w < 16) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  have hE := C.env
  have hw16 := A.w16
  have hwn := A.wn
  have hw : w = 16 * (C.P.n / 16) := by omega
  have ht : C.P.n - w = C.P.n % 16 := by omega
  by_cases hz : C.P.n % 16 = 0
  · refine ccbt 0x7968 0x7a30 false 2#5 0xc8#64 (BitVec.ofNat 64 0) A.inv hpc
      (fun b => (A.x2 b).trans (by rw [ht, hz])) rfl (fun T1 hI1 hp1 _ hpc1 => ?_)
    refine final hfr hI1 hpc1 (fun b => ((hp1 b).regs 5#5 (by decide)).trans (A.x5 b)) (fun b => ?_)
      (fun b => (A.hx b).keep (hp1 b).keep)
    rw [acc_ct, if_pos hz]; exact (A.hs b).keep (hp1 b).keep
  have hz' : (BitVec.ofNat 64 (C.P.n % 16) == 0#64) = false := by rw [ofNat_beq0 _ (by omega)]; simpa using hz
  refine ccbn 0x7968 false 2#5 0xc8#64 (BitVec.ofNat 64 (C.P.n % 16)) A.inv hpc
    (fun b => (A.x2 b).trans (by rw [ht])) hz' (fun T1 hI1 hp1 _ hpc1 => ?_)
  refine cblk [Op.veor 20#5 20#5 20#5, Op.veor 21#5 21#5 21#5] 0x796c hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cblk [Op.vnot 22#5 20#5] 0x7974 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  refine cop (.add 7#5 1#5 2#5) 0x7978 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  refine cop (.mov 6#5 2#5) 0x797c hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  have p15 := fun b => ((p13 b).trans (hp4 b)).trans (hp5 b)
  have x2 : ∀ b, (T4 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n % 16) := fun b =>
    (((p13 b).trans (hp4 b)).regs 2#5 (by decide)).trans ((A.x2 b).trans (by rw [ht]))
  have x23 : ∀ b, (T3 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n % 16) := fun b =>
    ((p13 b).regs 2#5 (by decide)).trans ((A.x2 b).trans (by rw [ht]))
  have v0 := fun b => p796c_v (he2 b)
  refine gloop w (C.P.n % 16) (by omega) (Nat.mod_lt _ (by omega)) (C.P.n % 16) T5 hI5 hpc5
    (fun b => ((hp5 b).regs 2#5 (by decide)).trans (x2 b)) (fun b => ?_) (by omega) le_rfl
    (fun b => by rw [(p15 b).mem]; exact A.fr b) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun T6 hI6 hp6 hpc6 h20 h21 => ?_)
  · rw [(hp5 b).regs 7#5 (by decide), he4 b, v_add _ 7#5 1#5 2#5 (by decide) (by decide) (by decide),
      (p13 b).regs 1#5 (by decide), x23 b, A.x1 b, ofs]
    try (congr 2; omega)
  · rw [Nat.sub_self, ((hp3 b).trans ((hp4 b).trans (hp5 b))).vregs 20#5 (by decide), (v0 b).1]
    simp [readBytes, leBytesToNum]
  · rw [Nat.sub_self, ((hp3 b).trans ((hp4 b).trans (hp5 b))).vregs 21#5 (by decide), (v0 b).2]
    rfl
  · rw [((hp4 b).trans (hp5 b)).vregs 22#5 (by decide), vnot_v (he3 b), (v0 b).1]
  refine cblk [Op.vand 20#5 20#5 21#5] 0x7998 hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  refine cblk ([Op.umov0 11#5 20#5, Op.umov1 12#5 20#5] ++ PB) 0x799c hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
  refine cblk [Op.veor 20#5 20#5 0#5] 0x7a18 hI8 hpc8 (fun T9 hI9 hp9 hpc9 _ => ?_)
  have p57 := fun b => ((hp6 b).trans (hp7 b))
  have k07 := fun b => ((p15 b).trans (p57 b)).keep
  have hx7 : ∀ b, Hx C b (T7 b) := fun b => (A.hx b).keep (k07 b)
  have hH8 : ∀ b, HSs (RR C b * (Acc C b (C.P.n / 16) + leBytesToNum (readBytes (C.E b).mem
      (C.P.inp + BitVec.ofNat 64 (16 * (C.P.n / 16))) (C.P.n % 16)) + 2 ^ 128) % p1305) (T8 b) := fun b => by
    have e := hs_upb 20#5 (he8 b) (RR C b) (Acc C b (C.P.n / 16)) (hx7 b).x15 (hx7 b).rk ((A.hs b).keep (k07 b))
    rwa [vand_v (he7 b), vand_mask _ _ (8 * (C.P.n % 16)) (by rw [h20 b]; exact le_rb_lt _ _ _) (h21 b),
      h20 b, hw] at e
  refine bloop w (C.P.n % 16) (by omega) (C.P.n % 16) T9 hI9 hpc9 (fun b => ?_) (fun b => ?_) (by omega) le_rfl
    (fun T10 hI10 hk10 hpc10 => ?_)
  · rw [((p57 b).trans ((hp8 b).trans (hp9 b))).regs 6#5 (by decide), he5 b,
      v_mov _ 6#5 2#5 (by decide) (by decide), x2 b]
  · rw [((p57 b).trans ((hp8 b).trans (hp9 b))).regs 0#5 (by decide), (p15 b).regs 0#5 (by decide), A.x0 b,
      Nat.sub_self, Nat.add_zero]
  have k810 := fun b => (hp9 b).keep.trans (hk10 b)
  refine final hfr hI10 hpc10 (fun b => ?_) (fun b => ?_) (fun b => (hx7 b).keep (((hp8 b).keep.trans (k810 b))))
  · rw [((k07 b).trans ((hp8 b).keep.trans (k810 b))).regs 5#5 (by decide)]; exact A.x5 b
  · rw [acc_ct, if_neg hz]; exact (hH8 b).keep (k810 b)

/-- From the 16-byte store loop to the tag. -/
theorem tailS (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtS C w S) (hpc : ∀ b, (S b).pc = pcOf 0x7940) : Reach k C.E S (TagPost C) :=
  sloop (fun _ _ A' hpc' hlt => t16 hfr A' hpc' hlt) _ w S rfl A hpc

end

end Q794O
end

section
/-!
# q794 open kernel: `open_128` (`0x1007afc`), at most 128 bytes
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem ev_ubfm (d n : BitVec 5) (i j : Nat) (g : G) :
    (Op.ubfm d n i j).ev g = g.wr d (evalBitfield .W64 .UBFM (g.r d) (g.r n) i j) := rfl

theorem ubfm_lsr4 (d x : BitVec 64) : evalBitfield .W64 .UBFM d x 4 63 = x >>> 4 := rfl

theorem v_ubfm4 (s : State) (v : Nat) (hv : v < 2 ^ 64) (h : s.regs.read 2#5 = BitVec.ofNat 64 v) :
    (execInstPure (Op.ubfm 4#5 2#5 4 63).instr s).regs.read 4#5 = BitVec.ofNat 64 (v / 16) := by
  rw [blk_r (l := [Op.ubfm 4#5 2#5 4 63]) (s := s) (t := execInstPure (Op.ubfm 4#5 2#5 4 63).instr s) (by decide) rfl 4#5]
  simp only [run, List.foldl_cons, List.foldl_nil, ev_ubfm, G.wr_r, if_true, ubfm_lsr4, G.of_r, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]

def L7b08 : List Op := [.vorr 0#5 24#5 24#5, .vorr 1#5 24#5 24#5, .vorr 2#5 24#5 24#5, .vorr 5#5 28#5 28#5,
  .vorr 6#5 28#5 28#5, .vorr 7#5 28#5 28#5, .vorr 10#5 29#5 29#5, .vorr 11#5 29#5 29#5, .vorr 12#5 29#5 29#5,
  .vorr 17#5 30#5 30#5, .vadd 15#5 17#5 25#5, .vadd 16#5 15#5 25#5]

theorem p7b08_q4 (g : G) : ((run L7b08 g).v 2#5, (run L7b08 g).v 7#5, (run L7b08 g).v 12#5, (run L7b08 g).v 17#5) =
    (g.v 24#5, g.v 28#5, g.v 29#5, g.v 30#5) := by
  simp only [run, L7b08, List.foldl_cons, List.foldl_nil, ev_vorr, ev_vadd, G.wv_v]
  simp (config := {decide := true}) only [if_true, if_false, BitVec.or_self]

theorem p7cdc_run (g : G) :
    (run p7cdc g).r 16#5 = (getSimdLane (Q794N.vadd (g.v 2#5) (g.v 24#5) &&& g.v 27#5) 64 0).truncate 64 ∧
    (run p7cdc g).r 17#5 = (getSimdLane (Q794N.vadd (g.v 2#5) (g.v 24#5) &&& g.v 27#5) 64 1).truncate 64 ∧
    (run p7cdc g).v 27#5 = Q794N.vadd (g.v 7#5) (g.v 28#5) := by
  simp only [run, p7cdc, List.foldl_cons, List.foldl_nil, ev_vorr, ev_vadd, ev_vand, ev_umov0, ev_umov1,
    G.wv_v, G.wr_r, G.wr_v, G.wv_r]
  simp (config := {decide := true}) only [if_true, if_false, BitVec.or_self, and_self]

/-- One ciphertext block from a vector register. -/
theorem hs_blk (C : Ctx) (b : Bool) (q : Nat) (n : BitVec 5) {s t : State}
    (he : t = ([Op.umov0 11#5 n, Op.umov1 12#5 n] ++ PB).foldl (fun s op => execInstPure op.instr s) s)
    (hv : (s.vregs.read n).toNat = leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (16 * q)) 16))
    (hH : HSs (Acc C b q) s) (hx : Hx C b s) : HSs (Acc C b (q + 1)) t := by
  rw [acc_step, ← hv]; exact hs_upb n he _ _ hx.x15 hx.rk hH

section
variable {k : State → State} {C : Ctx}

/-- `0x1007f44`: `x4 = x2 >> 4; x3 = x1`, hash the full blocks, then the store loop. -/
theorem o128h (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) (w : Nat)
    (hw : w = 0 ∨ w = 64) (hwn : w ≤ C.P.n) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x7f44)
    (x0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w)
    (x1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w)
    (x2 : ∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w))
    (x5 : ∀ b, (S b).regs.read 5#5 = C.P.data) (hx : ∀ b, Hx C b (S b))
    (hs : ∀ b, HSs (Acc C b (w / 16)) (S b)) (fr : ∀ b, Fresh C b w (S b).mem) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  refine cop (.ubfm 4#5 2#5 4 63) 0x7f44 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
  refine cop (.mov 3#5 1#5) 0x7f48 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  have p12 := fun b => (hp1 b).trans (hp2 b)
  refine hloop 0x7f4c 0x7940 0xfffffffffffff9f4#64 0xffffffffffffff80#64 w (C.P.n / 16) (by omega)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    ((C.P.n - w) / 16) (w / 16) T2 hI2 hpc2 (fun b => ?_) (fun b => ?_) (by omega) (by omega)
    (fun b => by rw [(p12 b).mem]; exact fr b) (fun b => (hs b).keep (p12 b).keep)
    (fun b => (hx b).keep (p12 b).keep) (fun T hT hp hpcT _ hHT => ?_)
  · rw [(hp2 b).regs 4#5 (by decide), he1 b]; exact v_ubfm4 _ _ (by omega) (x2 b)
  · rw [he2 b, v_mov _ 3#5 1#5 (by decide) (by decide), (hp1 b).regs 1#5 (by decide), x1 b]
    congr 2; omega
  have p := fun b => (p12 b).trans (hp b)
  refine tailS hfr ⟨hT, fun b => ((p b).regs 0#5 (by decide)).trans (x0 b),
    fun b => ((p b).regs 1#5 (by decide)).trans (x1 b), fun b => ((p b).regs 2#5 (by decide)).trans (x2 b),
    fun b => ((p b).regs 5#5 (by decide)).trans (x5 b), fun b => (hx b).keep (p b).keep, hHT,
    fun b => by rw [(p b).mem]; exact fr b, by omega, hwn⟩ hpcT

/-- `open_128`: from `0x1007afc` (at most 128 bytes) to the tag. -/
theorem o128 (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {S : Bool → State}
    (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x7afc) (hA : Args C S) (hR : ∀ b, Rdy C b (S b))
    (h128 : C.P.n ≤ 128) : Reach k C.E S (TagPost C) := by
  have hE := C.env
  have hn := nlt C
  refine cblk [Op.veor 25#5 25#5 25#5, Op.movz 11#5 1#16, Op.ins 25#5 11#5 4#5] 0x7afc hI hpc
    (fun T1 hI1 hp1 hpc1 _ => ?_)
  refine cblk L7b08 0x7b08 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cop (.movz 6#5 10#16) 0x7b38 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  let Φ : Nat → Bool → State → Prop := fun j b s =>
    q4 s 2#5 7#5 12#5 17#5 = DR^[10 - j] (X0 C b) ∧ Rdy C b s ∧ j ≤ 10 ∧
      ∀ i ∈ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5], s.regs.read i = argsF C i
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  refine rloop (k := k) (Q := TagPost C) (C := C) 0x7b3c p7b3c 0xfffffffffffffe64#64 Φ (by decide) p7b3c_dec
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (by decide) ?_ ?_ 10 T3 hI3 hpc3 (fun b => ?_) (fun b => ?_) (by omega) (by omega)
  · intro j b s t u hΦ he hp hp6
    obtain ⟨q, r, hj, a⟩ := hΦ
    refine ⟨?_, r.keep (hp.trans hp6), by omega, fun i hi => ?_⟩
    · have e1 : q4 u 2#5 7#5 12#5 17#5 = q4 t 2#5 7#5 12#5 17#5 := by
        unfold q4; rw [hp6.vregs _ (by decide), hp6.vregs _ (by decide), hp6.vregs _ (by decide),
          hp6.vregs _ (by decide)]
      rw [e1, kstep2 he r.v26, q, show 10 - j = (10 - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    · rw [(hp.trans hp6).regs i (by revert i hi; decide)]; exact a i hi
  · intro T4 hI4 hpc4 hΦ4
    refine cblk p7cdc 0x7cdc hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_) (hdl := p7cdc_dec)
    rw [p7cdc_len] at hpc5
    have hx5 : ∀ b, Hx C b (T5 b) := fun b => by
      obtain ⟨q, r, -, -⟩ := hΦ4 b
      have ev := p7cdc_run (G.of (T4 b))
      simp only [G.of_v] at ev
      rw [r.v24, r.v27, r.v28] at ev
      have q' := congrArg (fun x : V4 => x.1) q
      have q'' := congrArg (fun x : V4 => x.2.1) q
      simp only [q4, Nat.sub_zero] at q' q''
      rw [q', q''] at ev
      refine hx_key C b (T5 b) _ _ rfl rfl ?_ ?_ ?_ ?_ ?_
      · rw [blk_r (by decide) (he5 b)]; exact ev.1
      · rw [blk_r (by decide) (he5 b)]; exact ev.2.1
      · rw [blk_v (by decide) (he5 b)]; exact ev.2.2
      · rw [(hp5 b).regs _ (by decide)]; exact r.x15
      · rw [(hp5 b).vregs _ (by decide)]; exact r.v31
    refine cbl 0x7d1c 0x5900 0xffffffffffffdbe4#64 hI5 hpc5 (fun T6 hI6 hp6 x30 hpc6 => ?_)
    have p46 := fun b => (hp5 b).trans (hp6 b)
    have hA6 : Args C T6 := fun b i hi => ((p46 b).regs i (by revert i hi; decide)).trans ((hΦ4 b).2.2.2 i hi)
    refine helper (pcOf 0x7d20) C.P.adLen C.P.ad (fun _ => 0) hI6 hpc6 (hA6.get 3#5 _ rfl)
      (hA6.get 4#5 _ rfl) x30 (fun b i hi => (hE b).rdAd _ (inbuf1 _ _ _ (hE b).bAd hi)) (hE false).adLt
      (fun b => by rw [(p46 b).mem, (hΦ4 b).2.1.mem]; exact ad_E C b)
      (fun b => (hΦ4 b).2.1.hs.keep (p46 b).keep) (fun b => (hx5 b).keep (hp6 b).keep)
      (fun T7 hI7 hp7 hpc7 hH7 => ?_)
    have p47 := fun b => (p46 b).trans (hp7 b)
    have hA7 : RV T7 [0#5, 1#5, 2#5, 5#5] (argsF C) := fun b i hi =>
      ((p47 b).regs i (by revert i hi; decide)).trans ((hΦ4 b).2.2.2 i (by revert i hi; decide))
    have hx7 : ∀ b, Hx C b (T7 b) := fun b => (hx5 b).keep ((hp6 b).trans (hp7 b)).keep
    have hH7 : ∀ b, HSs (Acc C b 0) (T7 b) := fun b => by rw [Acc_zero]; exact hH7 b
    have fr7 : ∀ b, Fresh C b 0 (T7 b).mem := fun b => by
      rw [(p47 b).mem, (hΦ4 b).2.1.mem]; exact fresh0 C b
    have e0 := hA7.get 0#5 C.P.out rfl (by decide)
    have e1 := hA7.get 1#5 C.P.inp rfl (by decide)
    have e2 := hA7.get 2#5 (BitVec.ofNat 64 C.P.n) rfl (by decide)
    have e5 := hA7.get 5#5 C.P.data rfl (by decide)
    refine cop (.cmpi 2#5 64#12) 0x7d20 hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
    have ps : ∀ b, (T8 b).pstate = Poly.cmpf (BitVec.ofNat 64 C.P.n) ((64#12).zeroExtend 64) :=
      fun b => by rw [he8 b]; exact (v_cmpi _ 2#5 64#12 (by decide)).trans (congrArg (Poly.cmpf · _) (e2 b))
    by_cases hlt : C.P.n < 64
    · refine cbt 0x7d24 0x7f44 .LT 0x220#64 hI8 hpc8
        (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
        (fun T9 hI9 hp9 _ hpc9 => ?_)
      have p := fun b => (hp8 b).trans (hp9 b)
      refine o128h hfr 0 (Or.inl rfl) (Nat.zero_le _) hI9 hpc9 (fun b => ?_) (fun b => ?_) (fun b => ?_)
        (fun b => ((p b).regs _ (by decide)).trans (e5 b)) (fun b => (hx7 b).keep (p b).keep)
        (fun b => (hH7 b).keep (p b).keep) (fun b => by rw [(p b).mem]; exact fr7 b)
      · rw [(p b).regs _ (by decide), e0 b]; simp
      · rw [(p b).regs _ (by decide), e1 b]; simp
      · rw [(p b).regs _ (by decide), e2 b]; simp
    refine cbn 0x7d24 .LT 0x220#64 hI8 hpc8
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T9 hI9 hp9 _ hpc9 => ?_)
    have p79 := fun b => (hp8 b).trans (hp9 b)
    refine cld1 0x7d28 4 0#2 1#5 20#5 31#5 true C.P.inp hI9 hpc9
      (fun b => ((p79 b).regs _ (by decide)).trans (e1 b)) (fun b i hi => by
        have := rd_inp C b 0 64 (by omega) i hi; simpa using this)
      (fun T10 hI10 hp10 e10 ev10 hpc10 => ?_)
    have vv : ∀ b (q : Nat), q < 4 → ((T10 b).vregs.read (20#5 + BitVec.ofNat 5 q)).toNat =
        leBytesToNum (readBytes (C.E b).mem (C.P.inp + BitVec.ofNat 64 (16 * q)) 16) := fun b q hq => by
      rw [ev10 b q hq, le_read128, (p79 b).mem, (fr7 b).rb _ 16 (by omega) (by omega)]
    have hx10 : ∀ b, Hx C b (T10 b) := fun b => (hx7 b).keep ((p79 b).trans (hp10 b)).keep
    have hH10 : ∀ b, HSs (Acc C b 0) (T10 b) := fun b => (hH7 b).keep ((p79 b).trans (hp10 b)).keep
    refine cblk ([Op.umov0 11#5 20#5, Op.umov1 12#5 20#5] ++ PB) 0x7d2c hI10 hpc10 (fun U1 hJ1 hq1 hpu1 hf1 => ?_)
    refine cblk ([Op.umov0 11#5 21#5, Op.umov1 12#5 21#5] ++ PB) 0x7da8 hJ1 hpu1 (fun U2 hJ2 hq2 hpu2 hf2 => ?_)
    refine cblk ([Op.umov0 11#5 22#5, Op.umov1 12#5 22#5] ++ PB) 0x7e24 hJ2 hpu2 (fun U3 hJ3 hq3 hpu3 hf3 => ?_)
    refine cblk ([Op.umov0 11#5 23#5, Op.umov1 12#5 23#5] ++ PB) 0x7ea0 hJ3 hpu3 (fun U4 hJ4 hq4 hpu4 hf4 => ?_)
    have h1 : ∀ b, HSs (Acc C b 1) (U1 b) := fun b => hs_blk C b 0 20#5 (hf1 b) (vv b 0 (by omega)) (hH10 b) (hx10 b)
    have h2 : ∀ b, HSs (Acc C b 2) (U2 b) := fun b => hs_blk C b 1 21#5 (hf2 b)
      (by rw [(hq1 b).vregs _ (by decide)]; exact vv b 1 (by omega)) (h1 b) ((hx10 b).keep (hq1 b).keep)
    have h3 : ∀ b, HSs (Acc C b 3) (U3 b) := fun b => hs_blk C b 2 22#5 (hf3 b)
      (by rw [((hq1 b).trans (hq2 b)).vregs _ (by decide)]; exact vv b 2 (by omega)) (h2 b)
      ((hx10 b).keep ((hq1 b).trans (hq2 b)).keep)
    have h4 : ∀ b, HSs (Acc C b 4) (U4 b) := fun b => hs_blk C b 3 23#5 (hf4 b)
      (by rw [(((hq1 b).trans (hq2 b)).trans (hq3 b)).vregs _ (by decide)]; exact vv b 3 (by omega)) (h3 b)
      ((hx10 b).keep (((hq1 b).trans (hq2 b)).trans (hq3 b)).keep)
    have q14 := fun b => (((hq1 b).trans (hq2 b)).trans (hq3 b)).trans (hq4 b)
    refine cblk [Op.veor 20#5 20#5 0#5, Op.veor 21#5 21#5 5#5, Op.veor 22#5 22#5 10#5, Op.veor 23#5 23#5 15#5]
      0x7f1c hJ4 hpu4 (fun U5 hJ5 hq5 hpu5 _ => ?_)
    have p710 := fun b => (p79 b).keep.trans (hp10 b).keep
    have k5 := fun b => ((p710 b).trans (q14 b).keep).trans (hq5 b).keep
    refine cst1 0x7f2c 4 0#2 0#5 20#5 C.P.out hJ5 hpu5 (fun b => ((k5 b).regs _ (by decide)).trans (e0 b))
      (fun i hi => inbuf1 _ _ _ (hE false).bOut (by omega)) (fun U6 hJ6 hk6 e6 hw6 hpu6 => ?_)
    refine cop (.subi 2#5 2#5 64#12) 0x7f30 hJ6 hpu6 (fun U7 hJ7 hq7 hpu7 he7 => ?_)
    refine cblk p7f34 0x7f34 hJ7 hpu7 (fun U8 hJ8 hq8 hpu8 _ => ?_) (hdl := p7f34_dec)
    rw [p7f34_len] at hpu8
    have k68 := fun b => (hq7 b).keep.trans (hq8 b).keep
    have k58 := fun b => (hk6 b).trans (k68 b)
    refine o128h hfr 64 (Or.inr rfl) (by omega) hJ8 hpu8 (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun b => ((k5 b).trans (k58 b)).regs _ (by decide) |>.trans (e5 b))
      (fun b => (hx10 b).keep ((q14 b).keep.trans ((hq5 b).keep.trans (k58 b))))
      (fun b => (h4 b).keep ((hq5 b).keep.trans (k58 b))) (fun b => ?_)
    · rw [(k68 b).regs _ (by decide), e6 b]
    · rw [((q14 b).keep.trans ((hq5 b).keep.trans (k58 b))).regs _ (by decide), e10 b, if_pos rfl]
    · rw [(hq8 b).regs _ (by decide), he7 b, v_subi _ 2#5 2#5 64#12 (by decide) (by decide),
        (hk6 b).regs _ (by decide), (k5 b).regs _ (by decide), e2 b,
        ofNat_subk _ _ (by decide) (by omega) (by omega)]
    · rw [(hq8 b).mem, (hq7 b).mem]
      have hw := hw6 b
      rw [show C.P.out = C.P.out + BitVec.ofNat 64 0 by simp] at hw
      refine fresh_store C b 0 64 ?_ hw (by omega)
      rw [(hq5 b).mem, (q14 b).mem, (hp10 b).mem, (p79 b).mem]; exact fr7 b
  · rw [he3 b]; exact v_movz _ 6#5 10#16 (by decide)
  · have r : Rdy C b (T3 b) := (hR b).keep (p13 b)
    refine ⟨?_, r, by omega, fun i hi => ((p13 b).regs i (by revert i hi; decide)).trans (hA b i hi)⟩
    have ev := p7b08_q4 (G.of (T1 b))
    simp only [G.of_v] at ev
    unfold q4 X0
    rw [(hp3 b).vregs _ (by decide), (hp3 b).vregs _ (by decide), (hp3 b).vregs _ (by decide),
      (hp3 b).vregs _ (by decide), blk_v (by decide) (he2 b),
      blk_v (by decide) (he2 b), blk_v (by decide) (he2 b), blk_v (by decide) (he2 b), ev,
      (hp1 b).vregs _ (by decide), (hp1 b).vregs _ (by decide), (hp1 b).vregs _ (by decide),
      (hp1 b).vregs _ (by decide), (hR b).v24, (hR b).v28, (hR b).v29, (hR b).v30]
    rfl

end

end Q794O
end

section
/-!
# q794 open kernel: main-loop pieces (flags of negative counters, `subs`, 64-byte store chunks)
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem v_subs (s : State) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    (execInstPure (Op.subs d n m).instr s).regs.read d = s.regs.read n - s.regs.read m ∧
    (execInstPure (Op.subs d n m).instr s).pstate = Poly.cmpf (s.regs.read n) (s.regs.read m) := by
  have e : shiftVal .W64 (s.regs.read m) .LSL 0 = s.regs.read m := by
    show s.regs.read m <<< (0 % 64) = s.regs.read m
    exact BitVec.shiftLeft_zero _
  simp only [Op.instr, execInstPure, execAddSubShift, evalAddSub, rr s n hn, rr s m hm, e,
    Bool.false_eq_true, if_false, if_true, Poly.cmpf, ite_true, CpuState.advancePC, CpuState.setPState]
  exact ⟨by rw [wr_same _ d _ hd, Poly.subc64], trivial⟩

/-- Flags of `negative - 1`. -/
theorem cmpf_neg (m : Nat) (h1 : 1 ≤ m) (hm : m < 2 ^ 62) :
    (Poly.cmpf (0 - BitVec.ofNat 64 m) ((1#12).zeroExtend 64)).v = false ∧
    (Poly.cmpf (0 - BitVec.ofNat 64 m) ((1#12).zeroExtend 64)).n = true := by
  have ha : (0 - BitVec.ofNat 64 m).toNat = 2 ^ 64 - m := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp; omega
  have hb : ((1#12).zeroExtend 64 : BitVec 64).toNat = 1 := by decide
  generalize (0 - BitVec.ofNat 64 m) = a at ha
  generalize ((1#12).zeroExtend 64 : BitVec 64) = b at hb
  have hs : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65)).toNat = 2 ^ 65 - m - 1 := by
    have mb : (~~~b).msb = true := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_not]; simp; omega
    have ma : a.msb = true := by
      rw [BitVec.msb_eq_decide]; simp; omega
    simp only [if_true, BitVec.toNat_add, BitVec.toNat_signExtend, mb, ma, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat, if_true]
    omega
  have hr : ((AddWithCarry64 a (~~~b) true).1).toNat = 2 ^ 64 - m - 1 := by
    rw [Poly.sub_res, BitVec.toNat_sub]; omega
  have hr' : (AddWithCarry64 a (~~~b) true).1.msb = true := by
    rw [BitVec.msb_eq_decide, hr]; simp; omega
  refine ⟨?_, hr'⟩
  show ((((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~b).signExtend 65 + a.signExtend 65))).msb != (AddWithCarry64 a (~~~b) true).1.msb) = false
  rw [hr', BitVec.msb_eq_decide, hs]
  have : 2 ^ (65 - 1) ≤ 2 ^ 65 - m - 1 := by omega
  simp only [this, decide_true]; rfl

theorem ge_negm (m : Nat) (hm : m < 2 ^ 62) :
    ConditionHolds .GE (Poly.cmpf (0 - BitVec.ofNat 64 m) ((1#12).zeroExtend 64)) = false := by
  by_cases h : m = 0
  · subst h; decide
  obtain ⟨v, n⟩ := cmpf_neg m (by omega) hm
  simp only [ConditionHolds, v, n]; rfl

theorem gt_negm (m : Nat) (hm : m < 2 ^ 62) :
    ConditionHolds .GT (Poly.cmpf (0 - BitVec.ofNat 64 m) ((1#12).zeroExtend 64)) = false := by
  by_cases h : m = 0
  · subst h; decide
  obtain ⟨v, n⟩ := cmpf_neg m (by omega) hm
  simp only [ConditionHolds, v, n]; simp

theorem neg_step (m : Nat) (hm : m < 2 ^ 62) :
    0 - BitVec.ofNat 64 m - (1#12).zeroExtend 64 = 0 - BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

def L6f54 : List Op := p6ee0.drop 29

/-- Registers a hashing pass may change. -/
def DL : List (BitVec 5) := [3#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]
/-- Vector registers the main loop may change (all but `v27`, `v31`). -/
def VDL : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5,
  16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 28#5, 29#5, 30#5]

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- `0x1006db8`-`0x1007078`: rounds, one block hashed, rounds. -/
theorem half (q w : Nat) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x6db8)
    (h3 : ∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) (hq : 16 * q + 16 ≤ C.P.n)
    (hw : w ≤ 16 * q) (hf : ∀ b, Fresh C b w (S b).mem) (hH : ∀ b, HSs (Acc C b q) (S b))
    (hx : ∀ b, Hx C b (S b))
    (K : ∀ T, I C T → (∀ b, Pure [3#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5] VDL (S b) (T b)) →
      (∀ b, (T b).pc = pcOf 0x7078) →
      (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * (q + 1))) →
      (∀ b, HSs (Acc C b (q + 1)) (T b)) → Reach k C.E T Q) : Reach k C.E S Q := by
  refine cblk p6db8 0x6db8 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p6db8_dec)
  rw [p6db8_len] at hpc1
  refine hblk 0x6edc q w hI1 hpc1 (fun b => ((hp1 b).regs 3#5 (by decide)).trans (h3 b)) hq hw
    (fun b => by rw [(hp1 b).mem]; exact hf b) (fun b => (hH b).keep (hp1 b).keep)
    (fun b => (hx b).keep (hp1 b).keep) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
    (fun T2 hI2 hp2 hpc2 e3 hH2 => ?_)
  refine cblk L6f54 0x6f54 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_)
  refine K T3 hI3 (fun b => (((hp1 b).trans (hp2 b)).trans (hp3 b)).mono (by decide) (by decide)) hpc3
    (fun b => ((hp3 b).regs 3#5 (by decide)).trans (e3 b)) (fun b => (hH2 b).keep (hp3 b).keep)


/-- Loop A at `0x1006d40`: `x7 = a` passes of two blocks each. -/
theorem lA (w Q' : Nat) (hQ : 16 * Q' ≤ C.P.n) (v6 : BitVec 64) :
    ∀ a q (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x6d40) →
      (∀ b, (S b).regs.read 7#5 = BitVec.ofNat 64 a) → 1 ≤ a → a ≤ 10 →
      (∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) → q + 2 * a = Q' → w ≤ 16 * q →
      (∀ b, (S b).regs.read 6#5 = v6) →
      (∀ b, Fresh C b w (S b).mem) → (∀ b, HSs (Acc C b q) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure DL VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x7080) →
        (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Q')) →
        (∀ b, HSs (Acc C b Q') (T b)) → (∀ b, (T b).regs.read 7#5 = 0#64) →
        (∀ b, (T b).regs.read 6#5 = v6) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  intro a
  induction a with
  | zero => intros; omega
  | succ a ih =>
  intro q S hI hpc h7 h1 h10 h3 hqa hw h6 hf hH hx K
  refine hblk 0x6d40 q w hI hpc h3 (by omega) hw hf hH hx (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide) (fun T1 hI1 hp1 hpc1 e3 hH1 => ?_)
  have hf1 : ∀ b, Fresh C b w (T1 b).mem := fun b => by rw [(hp1 b).mem]; exact hf b
  refine half (q + 1) w hI1 hpc1 e3 (by omega) (by omega) hf1 hH1 (fun b => (hx b).keep (hp1 b).keep)
    (fun T2 hI2 hp2 hpc2 e3' hH2 => ?_)
  refine cop (.subsi 7#5 7#5 1#12) 0x7078 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  have x7 : ∀ b, (T2 b).regs.read 7#5 = BitVec.ofNat 64 (a + 1) := fun b =>
    (((hp1 b).trans (hp2 b)).regs 7#5 (by decide)).trans (h7 b)
  have ps : ∀ b, (T3 b).pstate = Poly.cmpf (BitVec.ofNat 64 (a + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he3 b]; exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x7 b))
  have v7 : ∀ b, (T3 b).regs.read 7#5 = BitVec.ofNat 64 a := fun b => by
    rw [he3 b]
    exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x7 b)).trans
      ((ofNat_subk (a + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have x6 : ∀ b, (T3 b).regs.read 6#5 = v6 := fun b => ((p13 b).regs 6#5 (by decide)).trans (h6 b)
  by_cases ha : 1 ≤ a
  · refine cbt 0x707c 0x6d40 .GT 0xfffffffffffffcc4#64 hI3 hpc3
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega) (fun T4 hI4 hp4 _ hpc4 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    refine ih (q + 2) T4 hI4 hpc4 (fun b => ((hp4 b).regs 7#5 (by decide)).trans (v7 b)) ha (by omega)
      (fun b => ((hp4 b).regs 3#5 (by decide)).trans (((hp3 b).regs 3#5 (by decide)).trans (e3' b) |>.trans
        (by rw [show q + 1 + 1 = q + 2 by omega])))
      (by omega) (by omega) (fun b => ((hp4 b).regs 6#5 (by decide)).trans (x6 b))
      (fun b => by rw [(p14 b).mem]; exact hf b)
      (fun b => by rw [show q + 2 = q + 1 + 1 by omega]; exact (hH2 b).keep ((hp3 b).trans (hp4 b)).keep)
      (fun b => (hx b).keep (p14 b).keep)
      (fun T hT hpT hpcT h3T hHT h7T h6T => K T hT (fun b => ((p14 b).trans (hpT b)).mono (by decide) (by decide))
        hpcT h3T hHT h7T h6T)
  · obtain rfl : a = 0 := by omega
    refine cbn 0x707c .GT 0xfffffffffffffcc4#64 hI3 hpc3
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide) (fun T4 hI4 hp4 _ hpc4 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    refine K T4 hI4 (fun b => (p14 b).mono (by decide) (by decide)) hpc4
      (fun b => ((hp4 b).regs 3#5 (by decide)).trans (((hp3 b).regs 3#5 (by decide)).trans (e3' b) |>.trans
        (by rw [← hqa])))
      (fun b => by rw [← hqa]; exact (hH2 b).keep ((hp3 b).trans (hp4 b)).keep)
      (fun b => ((hp4 b).regs 7#5 (by decide)).trans (v7 b)) (fun b => ((hp4 b).regs 6#5 (by decide)).trans (x6 b))

/-- Loop B, entered at the `x6` check `0x1007080`: `x6 = c` more single-block passes. -/
theorem lB (w Q' : Nat) (hQ : 16 * Q' ≤ C.P.n) :
    ∀ c m q (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x7080) →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 c) → (∀ b, (S b).regs.read 7#5 = 0 - BitVec.ofNat 64 m) →
      m + c ≤ 20 →
      (∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) → q + c = Q' → w ≤ 16 * q →
      (∀ b, Fresh C b w (S b).mem) → (∀ b, HSs (Acc C b q) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure DL VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x7088) →
        (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Q')) →
        (∀ b, HSs (Acc C b Q') (T b)) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  intro c
  induction c with
  | zero =>
    intro m q S hI hpc h6 h7 hmc h3 hqc hw hf hH hx K
    refine cop (.subsi 6#5 6#5 1#12) 0x7080 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
    refine cbn 0x7084 .GE 0xfffffffffffffd34#64 hI1 hpc1 (fun b => by
        rw [he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, ge_imm _ _ (by omega) (by decide)]
        decide) (fun T2 hI2 hp2 _ hpc2 => ?_)
    refine K T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).mono (by decide) (by decide)) hpc2
      (fun b => (((hp1 b).trans (hp2 b)).regs 3#5 (by decide)).trans ((h3 b).trans (by rw [← hqc]; rfl)))
      (fun b => by rw [← hqc]; exact (hH b).keep ((hp1 b).trans (hp2 b)).keep)
  | succ c ih =>
    intro m q S hI hpc h6 h7 hmc h3 hqc hw hf hH hx K
    refine cop (.subsi 6#5 6#5 1#12) 0x7080 hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
    refine cbt 0x7084 0x6db8 .GE 0xfffffffffffffd34#64 hI1 hpc1 (fun b => by
        rw [he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, ge_imm _ _ (by omega) (by decide)]
        simp) (fun T2 hI2 hp2 _ hpc2 => ?_)
    have p12 := fun b => (hp1 b).trans (hp2 b)
    have v6 : ∀ b, (T2 b).regs.read 6#5 = BitVec.ofNat 64 c := fun b => by
      rw [(hp2 b).regs 6#5 (by decide), he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1, h6 b,
        ofNat_subk (c + 1) 1 (by decide) (by omega) (by omega)]
      simp
    refine half q w hI2 hpc2 (fun b => ((p12 b).regs 3#5 (by decide)).trans (h3 b)) (by omega) hw
      (fun b => by rw [(p12 b).mem]; exact hf b) (fun b => (hH b).keep (p12 b).keep)
      (fun b => (hx b).keep (p12 b).keep) (fun T3 hI3 hp3 hpc3 e3 hH3 => ?_)
    refine cop (.subsi 7#5 7#5 1#12) 0x7078 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
    have x7 : ∀ b, (T3 b).regs.read 7#5 = 0 - BitVec.ofNat 64 m := fun b =>
      (((p12 b).trans (hp3 b)).regs 7#5 (by decide)).trans (h7 b)
    refine cbn 0x707c .GT 0xfffffffffffffcc4#64 hI4 hpc4 (fun b => by
        rw [he4 b, (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2, x7 b]; exact gt_negm m (by omega))
      (fun T5 hI5 hp5 _ hpc5 => ?_)
    have p35 := fun b => (hp4 b).trans (hp5 b)
    have p15 := fun b => ((p12 b).trans (hp3 b)).trans (p35 b)
    refine ih (m + 1) (q + 1) T5 hI5 hpc5 (fun b => ((((hp3 b).trans (p35 b))).regs 6#5 (by decide)).trans (v6 b))
      (fun b => by
        rw [(hp5 b).regs 7#5 (by decide), he4 b, (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1, x7 b,
          neg_step m (by omega)])
      (by omega) (fun b => ((p35 b).regs 3#5 (by decide)).trans (e3 b)) (by omega) (by omega)
      (fun b => by rw [(p15 b).mem]; exact hf b) (fun b => (hH3 b).keep (p35 b).keep)
      (fun b => (hx b).keep (p15 b).keep)
      (fun T hT hpT hpcT h3T hHT => K T hT (fun b => ((p15 b).trans (hpT b)).mono (by decide) (by decide))
        hpcT h3T hHT)


/-- `ld1 {v20-v23}, [x1], #64`; four ops; `st1 {v20-v23}, [x0], #64`. -/
theorem st64 (o : Nat) (l : List Op) (hl4 : l.length = 4) (hok : l.all Op.ok = true) (hdl : DecOk (o + 4) l)
    (hr : 0x5900 ≤ o + 4 ∧ o + 4 + 4 * l.length ≤ 0x7fe0) (h4 : (o + 4) % 4 = 0) (hD : Scratch (l.flatMap Op.dst))
    (h0 : (0#5 : BitVec 5) ∉ l.flatMap Op.dst) (h1 : (1#5 : BitVec 5) ∉ l.flatMap Op.dst)
    (hd1 : decode (word o) = some (.simdLdSt1Multi true true 0#2 4 (.gpr 1#5) true 31#5 20#5)) (hk1 : InK o)
    (hd2 : decode (word (o + 20)) = some (.simdLdSt1Multi false true 0#2 4 (.gpr 0#5) true 31#5 20#5))
    (hk2 : InK (o + 20)) (w : Nat) (hw : w + 64 ≤ C.P.n) {S : Bool → State} (hI : I C S)
    (hpc : ∀ b, (S b).pc = pcOf o)
    (x0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w)
    (x1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w) (fr : ∀ b, Fresh C b w (S b).mem)
    (K : ∀ T, I C T → (∀ b, Keep ([1#5] ++ l.flatMap Op.dst ++ [0#5]) (vrange 20#5 4 ++ l.flatMap Op.vdst ++ [])
        (S b) (T b)) → (∀ b, (T b).pc = pcOf (o + 24)) →
      (∀ b, (T b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + 64)) →
      (∀ b, (T b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + 64)) →
      (∀ b, Fresh C b (w + 64) (T b).mem) → Reach k C.E T Q) : Reach k C.E S Q := by
  have hE := C.env
  have hn := nlt C
  refine cld1 o 4 0#2 1#5 20#5 31#5 true (C.P.inp + BitVec.ofNat 64 w) hI hpc x1
    (fun b i hi => rd_inp C b w 64 hw i hi) (fun T1 hI1 hp1 e1 _ hpc1 => ?_) hd1 (by decide) hk1
  refine cblk l (o + 4) hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) hok hdl hr h4 hD
  have e20 : o + 4 + 4 * l.length = o + 20 := by rw [hl4]
  rw [e20] at hpc2
  refine cst1 (o + 20) 4 0#2 0#5 20#5 (C.P.out + BitVec.ofNat 64 w) hI2 hpc2
    (fun b => ((hp1 b).keep.trans (hp2 b).keep |>.regs 0#5 (by simpa using h0)).trans (x0 b))
    (fun i hi => by rw [ofs]; exact inbuf1 _ _ _ (hE false).bOut (by omega)) (fun T3 hI3 hk3 e3 hw3 hpc3 => ?_)
    hd2 hk2
  have e24 : o + 20 + 4 = o + 24 := by omega
  rw [e24] at hpc3
  refine K T3 hI3 (fun b => ((hp1 b).keep.trans (hp2 b).keep).trans (hk3 b)) hpc3 (fun b => ?_) (fun b => ?_)
    (fun b => ?_)
  · rw [e3 b, ofs]
  · rw [(hk3 b).regs 1#5 (by decide), (hp2 b).regs 1#5 h1, e1 b, if_pos rfl, ofs]
  · refine fresh_store C b w 64 ?_ (hw3 b) hw
    rw [(hp2 b).mem, (hp1 b).mem]; exact fr b

end

end Q794O
end

section
/-!
# q794 open kernel: the main loop (`0x1006cd0`)
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

section
variable {k : State → State} {C : Ctx}

/-- After the hashing at `0x1007088`: keystream, store 192 (then 64, 64) bytes. -/
theorem mtail (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) (w : Nat)
    (IH : ∀ T, AtM C (w + 320) T → (∀ b, (T b).pc = pcOf 0x6cd0) → Reach k C.E T (TagPost C))
    (hw16 : w % 16 = 0) (hge : 192 ≤ C.P.n - w) (Qf : Nat) (hQf : Qf = w / 16 + min 20 ((C.P.n - w) / 16))
    {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x7088)
    (x0 : ∀ b, (S b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 w)
    (x1 : ∀ b, (S b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 w)
    (x2 : ∀ b, (S b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w))
    (x3 : ∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Qf))
    (x5 : ∀ b, (S b).regs.read 5#5 = C.P.data) (hx : ∀ b, Hx C b (S b))
    (hs : ∀ b, HSs (Acc C b Qf) (S b)) (fr : ∀ b, Fresh C b w (S b).mem) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  refine cblk p7088 0x7088 hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p7088_dec)
  rw [p7088_len] at hpc1
  refine st64 0x717c p7180 rfl (by decide) p7180_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) w (by omega) hI1 hpc1
    (fun b => ((hp1 b).regs _ (by decide)).trans (x0 b)) (fun b => ((hp1 b).regs _ (by decide)).trans (x1 b))
    (fun b => by rw [(hp1 b).mem]; exact fr b) (fun T2 hI2 hk2 hpc2 y0 y1 f2 => ?_)
  refine st64 0x7194 p7198 rfl (by decide) p7198_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (w + 64) (by omega) hI2 hpc2 y0 y1 f2
    (fun T3 hI3 hk3 hpc3 z0 z1 f3 => ?_)
  refine st64 0x71ac p71b0 rfl (by decide) p71b0_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (w + 64 + 64) (by omega) hI3 hpc3 z0 z1 f3
    (fun T4 hI4 hk4 hpc4 u0 u1 f4 => ?_)
  have k14 := fun b => (((hp1 b).keep.trans (hk2 b)).trans (hk3 b)).trans (hk4 b)
  refine cop (.subi 2#5 2#5 192#12) 0x71c4 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  refine cblk p71c8 0x71c8 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p71c8_dec)
  rw [p71c8_len] at hpc6
  refine cop (.cmpi 2#5 64#12) 0x71d8 hI6 hpc6 (fun T7 hI7 hp7 hpc7 he7 => ?_)
  have k47 := fun b => ((hp5 b).trans (hp6 b)).trans (hp7 b)
  have k17 := fun b => (k14 b).trans (k47 b).keep
  have v2 : ∀ b, (T6 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - (w + 192)) := fun b => by
    rw [(hp6 b).regs _ (by decide), he5 b, v_subi _ 2#5 2#5 192#12 (by decide) (by decide),
      (k14 b).regs _ (by decide), x2 b, ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1 <;> omega
  have ps : ∀ b, (T7 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - (w + 192))) ((64#12).zeroExtend 64) :=
    fun b => by rw [he7 b]; exact (v_cmpi _ 2#5 64#12 (by decide)).trans (congrArg (Poly.cmpf · _) (v2 b))
  have hx7 : ∀ b, Hx C b (T7 b) := fun b => (hx b).keep (k17 b)
  have hs7 : ∀ b, HSs (Acc C b Qf) (T7 b) := fun b => (hs b).keep (k17 b)
  have e5 : ∀ b, (T7 b).regs.read 5#5 = C.P.data := fun b => ((k17 b).regs _ (by decide)).trans (x5 b)
  have e3 : ∀ b, (T7 b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Qf) := fun b =>
    ((k17 b).regs _ (by decide)).trans (x3 b)
  have e0 : ∀ b, (T7 b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + 192) := fun b =>
    ((k47 b).regs _ (by decide)).trans ((u0 b).trans (by rw [show w + 64 + 64 + 64 = w + 192 by omega]))
  have e1 : ∀ b, (T7 b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + 192) := fun b =>
    ((k47 b).regs _ (by decide)).trans ((u1 b).trans (by rw [show w + 64 + 64 + 64 = w + 192 by omega]))
  have fr7 : ∀ b, Fresh C b (w + 192) (T7 b).mem := fun b => by
    rw [(k47 b).mem, show w + 192 = w + 64 + 64 + 64 by omega]; exact f4 b
  have v2' : ∀ b, (T7 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - (w + 192)) := fun b =>
    ((hp7 b).regs _ (by decide)).trans (v2 b)
  by_cases h1 : C.P.n - (w + 192) < 64
  · refine cbt 0x71dc 0x7940 .LT 0x764#64 hI7 hpc7
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using h1) (fun T8 hI8 hp8 _ hpc8 => ?_)
    refine tailS hfr ⟨hI8, fun b => ((hp8 b).regs _ (by decide)).trans (e0 b),
      fun b => ((hp8 b).regs _ (by decide)).trans (e1 b), fun b => ((hp8 b).regs _ (by decide)).trans (v2' b),
      fun b => ((hp8 b).regs _ (by decide)).trans (e5 b), fun b => (hx7 b).keep (hp8 b).keep,
      fun b => ?_, fun b => by rw [(hp8 b).mem]; exact fr7 b, by omega, by omega⟩ hpc8
    · rw [show C.P.n / 16 = Qf by omega]; exact (hs7 b).keep (hp8 b).keep
  refine cbn 0x71dc .LT 0x764#64 hI7 hpc7
    (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using h1) (fun T8 hI8 hp8 _ hpc8 => ?_)
  have p78 := fun b => (hp7 b).trans (hp8 b)
  refine st64 0x71e0 p71e4 rfl (by decide) p71e4_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (w + 192) (by omega) hI8 hpc8
    (fun b => ((hp8 b).regs _ (by decide)).trans (e0 b)) (fun b => ((hp8 b).regs _ (by decide)).trans (e1 b))
    (fun b => by rw [(hp8 b).mem]; exact fr7 b) (fun T9 hI9 hk9 hpc9 a0 a1 f9 => ?_)
  refine cop (.subi 2#5 2#5 64#12) 0x71f8 hI9 hpc9 (fun T10 hI10 hp10 hpc10 he10 => ?_)
  refine cblk p71fc 0x71fc hI10 hpc10 (fun T11 hI11 hp11 hpc11 _ => ?_) (hdl := p71fc_dec)
  rw [p71fc_len] at hpc11
  refine cop (.cmpi 2#5 64#12) 0x720c hI11 hpc11 (fun T12 hI12 hp12 hpc12 he12 => ?_)
  have k812 := fun b => (((hp8 b).keep.trans (hk9 b)).trans ((hp10 b).trans ((hp11 b).trans (hp12 b))).keep)
  have w2 : ∀ b, (T11 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - (w + 256)) := fun b => by
    rw [(hp11 b).regs _ (by decide), he10 b, v_subi _ 2#5 2#5 64#12 (by decide) (by decide),
      (hk9 b).regs _ (by decide), (hp8 b).regs _ (by decide), v2' b,
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1 <;> omega
  have ps2 : ∀ b, (T12 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - (w + 256))) ((64#12).zeroExtend 64) :=
    fun b => by rw [he12 b]; exact (v_cmpi _ 2#5 64#12 (by decide)).trans (congrArg (Poly.cmpf · _) (w2 b))
  have g0 : ∀ b, (T12 b).regs.read 0#5 = C.P.out + BitVec.ofNat 64 (w + 256) := fun b =>
    (((hp10 b).trans ((hp11 b).trans (hp12 b))).regs _ (by decide)).trans ((a0 b).trans
      (by rw [show w + 192 + 64 = w + 256 by omega]))
  have g1 : ∀ b, (T12 b).regs.read 1#5 = C.P.inp + BitVec.ofNat 64 (w + 256) := fun b =>
    (((hp10 b).trans ((hp11 b).trans (hp12 b))).regs _ (by decide)).trans ((a1 b).trans
      (by rw [show w + 192 + 64 = w + 256 by omega]))
  have g2 : ∀ b, (T12 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - (w + 256)) := fun b =>
    ((hp12 b).regs _ (by decide)).trans (w2 b)
  have fr12 : ∀ b, Fresh C b (w + 256) (T12 b).mem := fun b => by
    rw [(hp12 b).mem, (hp11 b).mem, (hp10 b).mem, show w + 256 = w + 192 + 64 by omega]; exact f9 b
  by_cases h2 : C.P.n - (w + 256) < 64
  · refine cbt 0x7210 0x7940 .LT 0x730#64 hI12 hpc12
      (fun b => by rw [ps2 b, lt_imm _ _ (by omega) (by decide)]; simpa using h2) (fun T13 hI13 hp13 _ hpc13 => ?_)
    refine tailS hfr ⟨hI13, fun b => ((hp13 b).regs _ (by decide)).trans (g0 b),
      fun b => ((hp13 b).regs _ (by decide)).trans (g1 b), fun b => ((hp13 b).regs _ (by decide)).trans (g2 b),
      fun b => ((k812 b).trans (hp13 b).keep |>.regs _ (by decide)).trans (e5 b),
      fun b => (hx7 b).keep ((k812 b).trans (hp13 b).keep),
      fun b => ?_, fun b => by rw [(hp13 b).mem]; exact fr12 b, by omega, by omega⟩ hpc13
    rw [show C.P.n / 16 = Qf by omega]; exact (hs7 b).keep ((k812 b).trans (hp13 b).keep)
  refine cbn 0x7210 .LT 0x730#64 hI12 hpc12
    (fun b => by rw [ps2 b, lt_imm _ _ (by omega) (by decide)]; simpa using h2) (fun T13 hI13 hp13 _ hpc13 => ?_)
  refine st64 0x7214 p7218 rfl (by decide) p7218_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (w + 256) (by omega) hI13 hpc13
    (fun b => ((hp13 b).regs _ (by decide)).trans (g0 b)) (fun b => ((hp13 b).regs _ (by decide)).trans (g1 b))
    (fun b => by rw [(hp13 b).mem]; exact fr12 b) (fun T14 hI14 hk14 hpc14 c0 c1 f14 => ?_)
  refine cop (.subi 2#5 2#5 64#12) 0x722c hI14 hpc14 (fun T15 hI15 hp15 hpc15 he15 => ?_)
  refine cb 0x7230 0x6cd0 0xfffffffffffffaa0#64 hI15 hpc15 (fun T16 hI16 hp16 _ hpc16 => ?_)
  have p56 := fun b => (hp15 b).trans (hp16 b)
  have k15 := fun b => (k812 b).trans (((hp13 b).keep.trans (hk14 b)).trans (p56 b).keep)
  have hQ : Qf = (w + 320) / 16 := by omega
  refine IH T16 ⟨hI16, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ((k15 b).regs _ (by decide)).trans (e5 b), fun b => (hx7 b).keep (k15 b),
    fun b => by rw [← hQ]; exact (hs7 b).keep (k15 b), fun b => ?_, by omega, by omega⟩ hpc16
  · rw [(p56 b).regs _ (by decide), c0 b, show w + 256 + 64 = w + 320 by omega]
  · rw [(p56 b).regs _ (by decide), c1 b, show w + 256 + 64 = w + 320 by omega]
  · rw [(hp16 b).regs _ (by decide), he15 b, v_subi _ 2#5 2#5 64#12 (by decide) (by decide),
      (hk14 b).regs _ (by decide), (hp13 b).regs _ (by decide), g2 b,
      ofNat_subk _ _ (by decide) (by omega) (by omega)]
    congr 1 <;> omega
  · rw [(k15 b).regs _ (by decide), e3 b]; congr 2; omega
  · rw [(p56 b).mem, show w + 320 = w + 256 + 64 by omega]; exact f14 b


theorem rd_data (C : Ctx) (b : Bool) (j : Nat) (hj : j < 48) :
    IsReadable (C.E b).mem (C.P.data + BitVec.ofNat 64 j) :=
  rw_rd ((C.env b).aRw _ ((C.env b).dataA _ (inbuf1 _ _ _ (C.env b).bData hj)))

theorem v6_neg (nb : Nat) (h : 20 ≤ nb) (hn : nb < 2 ^ 62) :
    BitVec.ofNat 64 10 - BitVec.ofNat 64 (nb - 10) = 0 - BitVec.ofNat 64 (nb - 20) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

/-- The main loop at `0x1006cd0`. -/
theorem mloop (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    (Kt : ∀ w T, AtM C w T → (∀ b, (T b).pc = pcOf 0x7234) → C.P.n - w < 192 → Reach k C.E T (TagPost C)) :
    ∀ m w S, C.P.n - w = m → AtM C w S → (∀ b, (S b).pc = pcOf 0x6cd0) → Reach k C.E S (TagPost C) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w S hm A hpc
  have hE := C.env
  have hn := nlt C
  have hw16 := A.w16
  have hwn := A.wn
  refine cop (.cmpi 2#5 192#12) 0x6cd0 A.inv hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
  have ps : ∀ b, (T1 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((192#12).zeroExtend 64) :=
    fun b => by rw [he1 b]; exact (v_cmpi _ 2#5 192#12 (by decide)).trans (congrArg (Poly.cmpf · _) (A.x2 b))
  by_cases hlt : C.P.n - w < 192
  · refine cbt 0x6cd4 0x7234 .LT 0x560#64 hI1 hpc1
      (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt)
      (fun T2 hI2 hp2 _ hpc2 => Kt w T2 ?_ hpc2 hlt)
    have p := fun b => (hp1 b).trans (hp2 b)
    exact ⟨hI2, fun b => ((p b).regs _ (by decide)).trans (A.x0 b), fun b => ((p b).regs _ (by decide)).trans (A.x1 b),
      fun b => ((p b).regs _ (by decide)).trans (A.x2 b), fun b => ((p b).regs _ (by decide)).trans (A.x3 b),
      fun b => ((p b).regs _ (by decide)).trans (A.x5 b),
      fun b => (A.hx b).keep (p b).keep, fun b => (A.hs b).keep (p b).keep, fun b => by rw [(p b).mem]; exact A.fr b,
      A.w16, A.wn⟩
  refine cbn 0x6cd4 .LT 0x560#64 hI1 hpc1
    (fun b => by rw [ps b, lt_imm _ _ (by omega) (by decide)]; simpa using hlt) (fun T2 hI2 hp2 _ hpc2 => ?_)
  refine cblk p6cd8 0x6cd8 hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p6cd8_dec)
  rw [p6cd8_len] at hpc3
  refine cadr 0x6cdc 11#5 0xffffffffffff8724#64 0x1000400#64 hI3 hpc3 (fun T4 hI4 hp4 e4 hpc4 => ?_)
  refine cld4r 0x6ce0 11#5 0#5 0#5 false 0x1000400#64 hI4 hpc4 e4 (fun b i hi => (hE b).rdRo i (by omega))
    (fun T5 hI5 hp5 _ hpc5 => ?_)
  refine cblk p6ce4 0x6ce4 hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p6ce4_dec)
  rw [p6ce4_len] at hpc6
  have p16 := fun b => ((((hp1 b).trans (hp2 b)).trans (hp3 b)).trans ((hp4 b).trans (hp5 b))).trans (hp6 b)
  refine cld4r 0x6ce8 5#5 5#5 31#5 true C.P.data hI6 hpc6 (fun b => ((p16 b).regs _ (by decide)).trans (A.x5 b))
    (fun b i hi => rd_data C b i (by omega)) (fun T7 hI7 hp7 e7 hpc7 => ?_)
  refine cblk p6cec 0x6cec hI7 hpc7 (fun T8 hI8 hp8 hpc8 _ => ?_) (hdl := p6cec_dec)
  rw [p6cec_len] at hpc8
  refine cld4r 0x6cf0 5#5 10#5 31#5 true (C.P.data + 16#64) hI8 hpc8
    (fun b => ((hp8 b).regs _ (by decide)).trans ((e7 b).trans (if_pos rfl)))
    (fun b i hi => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs]; exact rd_data C b _ (by omega))
    (fun T9 hI9 hp9 e9 hpc9 => ?_)
  refine cblk p6cf4 0x6cf4 hI9 hpc9 (fun T10 hI10 hp10 hpc10 _ => ?_) (hdl := p6cf4_dec)
  rw [p6cf4_len] at hpc10
  refine cld4r 0x6cf8 5#5 15#5 0#5 false (C.P.data + 16#64 + 16#64) hI10 hpc10
    (fun b => ((hp10 b).regs _ (by decide)).trans ((e9 b).trans (if_pos rfl)))
    (fun b i hi => by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs, ofs]; exact rd_data C b _ (by omega))
    (fun T11 hI11 hp11 e11 hpc11 => ?_)
  refine cop (.subi 5#5 5#5 32#12) 0x6cfc hI11 hpc11 (fun T12 hI12 hp12 hpc12 he12 => ?_)
  refine cblk p6d00 0x6d00 hI12 hpc12 (fun T13 hI13 hp13 hpc13 _ => ?_) (hdl := p6d00_dec)
  rw [p6d00_len] at hpc13
  have p713 := fun b => (((((hp7 b).trans (hp8 b)).trans (hp9 b)).trans (hp10 b)).trans (hp11 b)).trans
    ((hp12 b).trans (hp13 b))
  have p113 := fun b => (p16 b).trans (p713 b)
  have y5 : ∀ b, (T13 b).regs.read 5#5 = C.P.data := fun b => by
    rw [(hp13 b).regs _ (by decide), he12 b, v_subi _ 5#5 5#5 32#12 (by decide) (by decide), e11 b, if_neg (by decide)]
    rw [BitVec.add_assoc, show (16#64 + 16#64 : BitVec 64) = (32#12).zeroExtend 64 from rfl, BitVec.add_sub_cancel]
  have y2 : ∀ b, (T13 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w) := fun b =>
    ((p113 b).regs _ (by decide)).trans (A.x2 b)
  -- the pass counts
  have hnb : 12 ≤ (C.P.n - w) / 16 := by omega
  refine cop (.ubfm 4#5 2#5 4 63) 0x6d1c hI13 hpc13 (fun T14 hI14 hp14 hpc14 he14 => ?_)
  refine cop (.subi 4#5 4#5 10#12) 0x6d20 hI14 hpc14 (fun T15 hI15 hp15 hpc15 he15 => ?_)
  refine cop (.movz 7#5 10#16) 0x6d24 hI15 hpc15 (fun T16 hI16 hp16 hpc16 he16 => ?_)
  refine cop (.subs 6#5 7#5 4#5) 0x6d28 hI16 hpc16 (fun T17 hI17 hp17 hpc17 he17 => ?_)
  refine cop (.csel 7#5 7#5 4#5 .LE) 0x6d2c hI17 hpc17 (fun T18 hI18 hp18 hpc18 he18 => ?_)
  have z4 : ∀ b, (T15 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16 - 10) := fun b => by
    rw [he15 b, v_subi _ 4#5 4#5 10#12 (by decide) (by decide), 
      he14 b, v_ubfm4 _ _ (by omega) (y2 b), ofNat_subk _ _ (by decide) (by omega) (by omega)]
  have z7 : ∀ b, (T16 b).regs.read 7#5 = BitVec.ofNat 64 10 := fun b => by
    rw [he16 b, v_movz _ 7#5 10#16 (by decide)]; rfl
  have z4' : ∀ b, (T16 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16 - 10) := fun b =>
    ((hp16 b).regs _ (by decide)).trans (z4 b)
  have s17 := fun b => v_subs (T16 b) 6#5 7#5 4#5 (by decide) (by decide) (by decide)
  have z6 : ∀ b, (T17 b).regs.read 6#5 = BitVec.ofNat 64 10 - BitVec.ofNat 64 ((C.P.n - w) / 16 - 10) := fun b => by
    rw [he17 b, (s17 b).1, z7 b, z4' b]
  have zA : ∀ b, (T18 b).regs.read 7#5 = BitVec.ofNat 64 (min 10 ((C.P.n - w) / 16 - 10)) := fun b => by
    rw [he18 b, v_csel _ 7#5 7#5 4#5 .LE (by decide) (by decide) (by decide), (hp17 b).regs 7#5 (by decide),
      (hp17 b).regs 4#5 (by decide), z7 b, z4' b, he17 b, (s17 b).2, z7 b, z4' b,
      cond_le _ _ (by rw [toNat_ofNat_lt _ (by omega)]; omega) (by rw [toNat_ofNat_lt _ (by omega)]; omega),
      toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : 10 ≤ (C.P.n - w) / 16 - 10
    · simp only [h, decide_true, if_true]; congr 1; omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false]; congr 1; omega
  have hA1 : 1 ≤ min 10 ((C.P.n - w) / 16 - 10) := by omega
  refine ccbn 0x6d30 false 7#5 0x88#64 (BitVec.ofNat 64 (min 10 ((C.P.n - w) / 16 - 10))) hI18 hpc18 zA
    (by rw [ofNat_beq0 _ (by omega)]; simp; omega) (fun T19 hI19 hp19 _ hpc19 => ?_)
  refine cblk p6d34 0x6d34 hI19 hpc19 (fun T20 hI20 hp20 hpc20 _ => ?_) (hdl := p6d34_dec)
  rw [p6d34_len] at hpc20
  have p1420 := fun b => (((((hp14 b).trans (hp15 b)).trans (hp16 b)).trans (hp17 b)).trans (hp18 b)).trans
    ((hp19 b).trans (hp20 b))
  have P := fun b => (p113 b).trans (p1420 b)
  have hx20 : ∀ b, Hx C b (T20 b) := fun b => (A.hx b).keep (P b).keep
  have hs20 : ∀ b, HSs (Acc C b (w / 16)) (T20 b) := fun b => (A.hs b).keep (P b).keep
  have fr20 : ∀ b, Fresh C b w (T20 b).mem := fun b => by rw [(P b).mem]; exact A.fr b
  have w6 : ∀ b, (T20 b).regs.read 6#5 = BitVec.ofNat 64 10 - BitVec.ofNat 64 ((C.P.n - w) / 16 - 10) := fun b =>
    (((hp18 b).trans ((hp19 b).trans (hp20 b))).regs _ (by decide)).trans (z6 b)
  have w7 : ∀ b, (T20 b).regs.read 7#5 = BitVec.ofNat 64 (min 10 ((C.P.n - w) / 16 - 10)) := fun b =>
    (((hp19 b).trans (hp20 b)).regs _ (by decide)).trans (zA b)
  have w3 : ∀ b, (T20 b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * (w / 16)) := fun b => by
    rw [(P b).regs _ (by decide), A.x3 b]; congr 2; omega
  have IH : ∀ T, AtM C (w + 320) T → (∀ b, (T b).pc = pcOf 0x6cd0) → Reach k C.E T (TagPost C) :=
    fun T A' hpc' => ih (C.P.n - (w + 320)) (by omega) (w + 320) T rfl A' hpc'
  refine lA w (w / 16 + 2 * min 10 ((C.P.n - w) / 16 - 10)) (by omega) _ (min 10 ((C.P.n - w) / 16 - 10)) (w / 16)
    T20 hI20 hpc20 w7 hA1 (by omega) w3 rfl (by omega) w6 fr20 hs20 hx20 (fun T21 hI21 hp21 hpc21 h3 hH h7 h6 => ?_)
  have Q := fun b => (P b).trans (hp21 b)
  by_cases h20 : 20 ≤ (C.P.n - w) / 16
  · refine cop (.subsi 6#5 6#5 1#12) 0x7080 hI21 hpc21 (fun T22 hI22 hp22 hpc22 he22 => ?_)
    refine cbn 0x7084 .GE 0xfffffffffffffd34#64 hI22 hpc22 (fun b => by
        rw [he22 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, v6_neg _ h20 (by omega)]
        exact ge_negm _ (by omega)) (fun T23 hI23 hp23 _ hpc23 => ?_)
    have R := fun b => (Q b).trans ((hp22 b).trans (hp23 b))
    refine mtail hfr w IH hw16 (by omega) _ (by omega) hI23 hpc23
      (fun b => ((R b).regs _ (by decide)).trans (A.x0 b)) (fun b => ((R b).regs _ (by decide)).trans (A.x1 b))
      (fun b => ((R b).regs _ (by decide)).trans (A.x2 b))
      (fun b => (((hp22 b).trans (hp23 b)).regs _ (by decide)).trans (h3 b))
      (fun b => ((((p1420 b).trans (hp21 b)).trans ((hp22 b).trans (hp23 b))).regs _ (by decide)).trans (y5 b))
      (fun b => (A.hx b).keep (R b).keep)
      (fun b => (hH b).keep ((hp22 b).trans (hp23 b)).keep) (fun b => by rw [(R b).mem]; exact A.fr b)
  · refine lB w (C.P.n / 16) (by omega) (20 - (C.P.n - w) / 16) 0 _ T21 hI21 hpc21 (fun b => by
        rw [h6 b, ofNat_sub_ofNat _ _ (by omega) (by omega)]; congr 1; omega)
      (fun b => by rw [h7 b]; rfl) (by omega) h3 (by omega) (by omega)
      (fun b => by rw [(hp21 b).mem]; exact fr20 b) hH (fun b => (hx20 b).keep (hp21 b).keep)
      (fun T22 hI22 hp22 hpc22 h3' hH' => ?_)
    have R := fun b => (Q b).trans (hp22 b)
    refine mtail hfr w IH hw16 (by omega) _ (by omega) hI22 hpc22
      (fun b => ((R b).regs _ (by decide)).trans (A.x0 b)) (fun b => ((R b).regs _ (by decide)).trans (A.x1 b))
      (fun b => ((R b).regs _ (by decide)).trans (A.x2 b)) h3'
      (fun b => ((((p1420 b).trans (hp21 b)).trans (hp22 b)).regs _ (by decide)).trans (y5 b))
      (fun b => (A.hx b).keep (R b).keep) hH' (fun b => by rw [(R b).mem]; exact A.fr b)

end

end Q794O
end

section
/-!
# q794 open kernel: the round/hash loops of `open_tail_128` and `open_tail_64`

Shape: `o: rounds; subs x6, x6, #1; b.gt o; oc: cbz x4, oe; subs x4, x4, #1; ldp x11, x12, [x3], #16; PB; b o`.
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- Registers the tail loops may change. -/
def DLt : List (BitVec 5) := [3#5, 4#5, 6#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5]

/-- The fixed shape of a tail loop. -/
structure TL (o : Nat) (l : List Op) (oc oe : Nat) (offg offz offb : BitVec 64) : Prop where
  hl : o + 4 * l.length + 8 = oc
  hok : l.all Op.ok = true
  hdl : DecOk o l
  hr : 0x5900 ≤ o ∧ o + 4 * l.length ≤ 0x7fe0
  h4 : o % 4 = 0
  hD : Scratch (l.flatMap Op.dst)
  hDs : l.flatMap Op.dst = []
  hVs : ∀ j ∈ l.flatMap Op.vdst, j ∈ VDL
  hds6 : decode (word (o + 4 * l.length)) = some (Op.subsi 6#5 6#5 1#12).instr
  hks6 : InK (o + 4 * l.length)
  hdg : decode (word (o + 4 * l.length + 4)) = some (.bCond .GT offg)
  hkg : InK (o + 4 * l.length + 4)
  htg : pcOf (o + 4 * l.length + 4) + offg = pcOf o
  hdz : decode (word oc) = some (.cbz .W64 false (.gpr 4#5) offz)
  hkz : InK oc
  htz : pcOf oc + offz = pcOf oe
  hd4 : decode (word (oc + 4)) = some (Op.subsi 4#5 4#5 1#12).instr
  hk4 : InK (oc + 4)
  hd1 : decode (word (oc + 8)) = some (.ldp .W64 false (.gpr 11#5) (.gpr 12#5) (.PostIndex (.gpr 3#5) 0x10#64))
  hk1 : InK (oc + 8)
  hd2 : DecOk (oc + 12) PB
  hr2 : 0x5900 ≤ oc + 12 ∧ oc + 12 + 4 * PB.length ≤ 0x7fe0
  h42 : (oc + 12) % 4 = 0
  hdb : decode (word (oc + 128)) = some (.b offb)
  hkb : InK (oc + 128)
  htb : pcOf (oc + 128) + offb = pcOf o

theorem tl128 : TL 0x7610 p7610 0x7728 0x77ac 0xfffffffffffffeec#64 0x84#64 0xfffffffffffffe68#64 :=
  ⟨rfl, by decide, p7610_dec, by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide,
    by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide,
    by decide +kernel, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide⟩

theorem tl64 : TL 0x7818 p7818 0x78a8 0x792c 0xffffffffffffff74#64 0x84#64 0xfffffffffffffef0#64 :=
  ⟨rfl, by decide, p7818_dec, by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide,
    by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide,
    by decide +kernel, by decide, by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide⟩

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- Rounds and `subs x6; b.gt`, once. -/
theorem tl_round {o : Nat} {l : List Op} {oc oe : Nat} {offg offz offb : BitVec 64}
    (h : TL o l oc oe offg offz offb) (v : BitVec 64) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf o)
    (h6 : ∀ b, (S b).regs.read 6#5 = v)
    (K : ∀ T, I C T → (∀ b, Pure [6#5] VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf (o + 4 * l.length + 4)) →
      (∀ b, (T b).regs.read 6#5 = v - (1#12).zeroExtend 64) →
      (∀ b, (T b).pstate = Poly.cmpf v ((1#12).zeroExtend 64)) → Reach k C.E T Q) : Reach k C.E S Q := by
  refine cblk l o hI hpc (fun T1 hI1 hp1 hpc1 _ => ?_) h.hok h.hdl h.hr h.h4 h.hD
  refine cop (.subsi 6#5 6#5 1#12) _ hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_) rfl h.hds6 h.hks6 (by decide)
  have x6 : ∀ b, (T1 b).regs.read 6#5 = v := fun b =>
    ((hp1 b).regs 6#5 (by rw [h.hDs]; decide)).trans (h6 b)
  refine K T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).mono (fun j hj => ?_) (fun j hj => ?_)) hpc2 (fun b => ?_)
    (fun b => ?_)
  · rw [h.hDs] at hj; simpa [Op.dst] using hj
  · rcases List.mem_append.1 hj with hj | hj
    · exact h.hVs j hj
    · simp [Op.vdst] at hj
  · rw [he2 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1.trans (congrArg (· - _) (x6 b))
  · rw [he2 b]; exact (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x6 b))

/-- Phase 1: rounds only while `x6 > 0`. -/
theorem tl_p1 {o : Nat} {l : List Op} {oc oe : Nat} {offg offz offb : BitVec 64}
    (h : TL o l oc oe offg offz offb) :
    ∀ j (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf o) → (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 j) →
      1 ≤ j → j ≤ 10 →
      (∀ T, I C T → (∀ b, Pure [6#5] VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf oc) →
        (∀ b, (T b).regs.read 6#5 = 0 - BitVec.ofNat 64 0) → Reach k C.E T Q) → Reach k C.E S Q := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
  intro S hI hpc h6 h1 h10 K
  refine tl_round h _ hI hpc h6 (fun T1 hI1 hp1 hpc1 x6 ps => ?_)
  have v6 : ∀ b, (T1 b).regs.read 6#5 = BitVec.ofNat 64 j := fun b =>
    (x6 b).trans ((ofNat_subk (j + 1) 1 (by decide) (by omega) (by omega)).trans (by simp))
  by_cases hj : 1 ≤ j
  · refine cbt _ o .GT offg hI1 hpc1 (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega)
      (fun T2 hI2 hp2 _ hpc2 => ih T2 hI2 hpc2 (fun b => ((hp2 b).regs 6#5 (by decide)).trans (v6 b)) hj (by omega)
        (fun T hT hpT hpcT h6T => K T hT (fun b => (((hp1 b).trans (hp2 b)).trans (hpT b)).mono (by decide)
          (by decide)) hpcT h6T)) h.hdg h.hkg h.htg
  · obtain rfl : j = 0 := by omega
    refine cbn _ .GT offg hI1 hpc1 (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide)
      (fun T2 hI2 hp2 _ hpc2 => K T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).mono (by decide) (by decide))
        (fun b => (hpc2 b).trans (by rw [← h.hl])) (fun b => ((hp2 b).regs 6#5 (by decide)).trans
          ((v6 b).trans (by decide)))) h.hdg h.hkg

/-- Phase 2: one block hashed and one round per pass, `x4 = c` passes. -/
theorem tl_p2 {o : Nat} {l : List Op} {oc oe : Nat} {offg offz offb : BitVec 64}
    (h : TL o l oc oe offg offz offb) (w Q' : Nat) (hQ : 16 * Q' ≤ C.P.n) :
    ∀ c m q (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf oc) →
      (∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 c) → (∀ b, (S b).regs.read 6#5 = 0 - BitVec.ofNat 64 m) →
      m + c ≤ 20 →
      (∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) → q + c = Q' → w ≤ 16 * q →
      (∀ b, Fresh C b w (S b).mem) → (∀ b, HSs (Acc C b q) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure DLt VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf oe) →
        (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Q')) →
        (∀ b, HSs (Acc C b Q') (T b)) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  intro c
  induction c with
  | zero =>
    intro m q S hI hpc h4 h6 hmc h3 hqc hw hf hH hx K
    refine ccbt oc oe false 4#5 offz _ hI hpc h4 rfl (fun T1 hI1 hp1 _ hpc1 => ?_) h.hdz h.hkz h.htz
    refine K T1 hI1 (fun b => (hp1 b).mono (by decide) (by decide)) hpc1
      (fun b => ((hp1 b).regs 3#5 (by decide)).trans (by rw [h3 b, show q = Q' by omega]))
      (fun b => by rw [show Q' = q by omega]; exact (hH b).keep (hp1 b).keep)
  | succ c ih =>
    intro m q S hI hpc h4 h6 hmc h3 hqc hw hf hH hx K
    refine ccbn oc false 4#5 offz _ hI hpc h4 (by rw [ofNat_beq0 _ (by omega)]; simp) (fun T1 hI1 hp1 _ hpc1 => ?_)
      h.hdz h.hkz
    refine cop (.subsi 4#5 4#5 1#12) (oc + 4) hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_) rfl h.hd4 h.hk4 (by decide)
    have p12 := fun b => (hp1 b).trans (hp2 b)
    refine hblk (oc + 8) q w hI2 hpc2 (fun b => ((p12 b).regs 3#5 (by decide)).trans (h3 b)) (by omega) hw
      (fun b => by rw [(p12 b).mem]; exact hf b) (fun b => (hH b).keep (p12 b).keep) (fun b => (hx b).keep (p12 b).keep)
      h.hd1 h.hk1 h.hd2 h.hr2 h.h42 (fun T3 hI3 hp3 hpc3 e3 hH3 => ?_)
    refine cb (oc + 128) o offb hI3 (fun b => (hpc3 b).trans (by rw [show oc + 8 + 120 = oc + 128 by omega]))
      (fun T4 hI4 hp4 _ hpc4 => ?_) h.hdb h.hkb h.htb
    have p14 := fun b => ((p12 b).trans (hp3 b)).trans (hp4 b)
    have v4 : ∀ b, (T4 b).regs.read 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [((hp3 b).trans (hp4 b)).regs 4#5 (by decide), he2 b, (v_subsi _ 4#5 4#5 1#12 (by decide) (by decide)).1,
        (hp1 b).regs 4#5 (by decide), h4 b, ofNat_subk (c + 1) 1 (by decide) (by omega) (by omega)]
      simp
    refine tl_round h _ hI4 hpc4 (fun b => (p14 b |>.regs 6#5 (by decide)).trans (h6 b))
      (fun T5 hI5 hp5 hpc5 x6 ps => ?_)
    refine cbn _ .GT offg hI5 hpc5 (fun b => by rw [ps b]; exact gt_negm m (by omega))
      (fun T6 hI6 hp6 _ hpc6 => ?_) h.hdg h.hkg
    have p56 := fun b => (hp5 b).trans (hp6 b)
    have p16 := fun b => (p14 b).trans (p56 b)
    refine ih (m + 1) (q + 1) T6 hI6 (fun b => (hpc6 b).trans (by rw [← h.hl]))
      (fun b => ((p56 b).regs 4#5 (by decide)).trans (v4 b))
      (fun b => ((hp6 b).regs 6#5 (by decide)).trans ((x6 b).trans (neg_step m (by omega))))
      (by omega) (fun b => (((hp4 b).trans (p56 b)).regs 3#5 (by decide)).trans (e3 b)) (by omega) (by omega)
      (fun b => by rw [(p16 b).mem]; exact hf b) (fun b => (hH3 b).keep ((hp4 b).trans (p56 b)).keep)
      (fun b => (hx b).keep (p16 b).keep)
      (fun T hT hpT hpcT h3T hHT => K T hT (fun b => ((p16 b).trans (hpT b)).mono (by decide) (by decide))
        hpcT h3T hHT)

end

end Q794O
end

section
/-!
# q794 open kernel: `open_tail` (`0x1007234`): tails of 192, 128 and 64 bytes
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

section
variable {k : State → State} {Q : (Bool → State) → Prop} {C : Ctx}

/-- Loop C at `0x10072b4` (tail 192): one block hashed and one round per pass, `x7 = a` passes. -/
theorem lC (w Q' : Nat) (hQ : 16 * Q' ≤ C.P.n) (v6 : BitVec 64) :
    ∀ a q (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x72b4) →
      (∀ b, (S b).regs.read 7#5 = BitVec.ofNat 64 a) → 1 ≤ a → a ≤ 10 →
      (∀ b, (S b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * q)) → q + a = Q' → w ≤ 16 * q →
      (∀ b, (S b).regs.read 6#5 = v6) →
      (∀ b, Fresh C b w (S b).mem) → (∀ b, HSs (Acc C b q) (S b)) → (∀ b, Hx C b (S b)) →
      (∀ T, I C T → (∀ b, Pure DL VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x74cc) →
        (∀ b, (T b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * Q')) →
        (∀ b, HSs (Acc C b Q') (T b)) → (∀ b, (T b).regs.read 7#5 = 0#64) →
        (∀ b, (T b).regs.read 6#5 = v6) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  have hn := nlt C
  intro a
  induction a with
  | zero => intros; omega
  | succ a ih =>
  intro q S hI hpc h7 h1 h10 h3 hqa hw h6 hf hH hx K
  refine hblk 0x72b4 q w hI hpc h3 (by omega) hw hf hH hx (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide) (fun T1 hI1 hp1 hpc1 e3 hH1 => ?_)
  refine cblk p732c 0x732c hI1 hpc1 (fun T2 hI2 hp2 hpc2 _ => ?_) (hdl := p732c_dec)
  rw [p732c_len] at hpc2
  refine cop (.subsi 7#5 7#5 1#12) 0x74c4 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  have x7 : ∀ b, (T2 b).regs.read 7#5 = BitVec.ofNat 64 (a + 1) := fun b =>
    (((hp1 b).trans (hp2 b)).regs 7#5 (by decide)).trans (h7 b)
  have ps : ∀ b, (T3 b).pstate = Poly.cmpf (BitVec.ofNat 64 (a + 1)) ((1#12).zeroExtend 64) := fun b => by
    rw [he3 b]; exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2.trans (congrArg (Poly.cmpf · _) (x7 b))
  have v7 : ∀ b, (T3 b).regs.read 7#5 = BitVec.ofNat 64 a := fun b => by
    rw [he3 b]
    exact (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1.trans ((congrArg (· - _) (x7 b)).trans
      ((ofNat_subk (a + 1) 1 (by decide) (by omega) (by omega)).trans (by simp)))
  have x6 : ∀ b, (T3 b).regs.read 6#5 = v6 := fun b => ((p13 b).regs 6#5 (by decide)).trans (h6 b)
  have y3 : ∀ b, (T3 b).regs.read 3#5 = C.P.inp + BitVec.ofNat 64 (16 * (q + 1)) := fun b =>
    (((hp2 b).trans (hp3 b)).regs 3#5 (by decide)).trans (e3 b)
  have yH : ∀ b, HSs (Acc C b (q + 1)) (T3 b) := fun b => (hH1 b).keep ((hp2 b).trans (hp3 b)).keep
  by_cases ha : 1 ≤ a
  · refine cbt 0x74c8 0x72b4 .GT 0xfffffffffffffdec#64 hI3 hpc3
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; simp; omega) (fun T4 hI4 hp4 _ hpc4 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    refine ih (q + 1) T4 hI4 hpc4 (fun b => ((hp4 b).regs 7#5 (by decide)).trans (v7 b)) ha (by omega)
      (fun b => ((hp4 b).regs 3#5 (by decide)).trans (y3 b)) (by omega) (by omega)
      (fun b => ((hp4 b).regs 6#5 (by decide)).trans (x6 b))
      (fun b => by rw [(p14 b).mem]; exact hf b) (fun b => (yH b).keep (hp4 b).keep)
      (fun b => (hx b).keep (p14 b).keep)
      (fun T hT hpT hpcT h3T hHT h7T h6T => K T hT (fun b => ((p14 b).trans (hpT b)).mono (by decide) (by decide))
        hpcT h3T hHT h7T h6T)
  · obtain rfl : a = 0 := by omega
    refine cbn 0x74c8 .GT 0xfffffffffffffdec#64 hI3 hpc3
      (fun b => by rw [ps b, gt_imm _ _ (by omega) (by decide)]; decide) (fun T4 hI4 hp4 _ hpc4 => ?_)
    have p14 := fun b => (p13 b).trans (hp4 b)
    refine K T4 hI4 (fun b => (p14 b).mono (by decide) (by decide)) hpc4
      (fun b => ((hp4 b).regs 3#5 (by decide)).trans ((y3 b).trans (by rw [← hqa])))
      (fun b => by rw [← hqa]; exact (yH b).keep (hp4 b).keep)
      (fun b => ((hp4 b).regs 7#5 (by decide)).trans (v7 b)) (fun b => ((hp4 b).regs 6#5 (by decide)).trans (x6 b))

/-- Loop D (tail 192), entered at the `x6` check `0x10074cc`: `x6 = c` more rounds. -/
theorem lD : ∀ c m (S : Bool → State), I C S → (∀ b, (S b).pc = pcOf 0x74cc) →
      (∀ b, (S b).regs.read 6#5 = BitVec.ofNat 64 c) → (∀ b, (S b).regs.read 7#5 = 0 - BitVec.ofNat 64 m) →
      m + c ≤ 20 →
      (∀ T, I C T → (∀ b, Pure [6#5, 7#5] VDL (S b) (T b)) → (∀ b, (T b).pc = pcOf 0x74d4) → Reach k C.E T Q) →
      Reach k C.E S Q := by
  intro c
  induction c with
  | zero =>
    intro m S hI hpc h6 h7 hmc K
    refine cop (.subsi 6#5 6#5 1#12) 0x74cc hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
    refine cbn 0x74d0 .GE 0xfffffffffffffe5c#64 hI1 hpc1 (fun b => by
        rw [he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, ge_imm _ _ (by omega) (by decide)]
        decide) (fun T2 hI2 hp2 _ hpc2 => ?_)
    exact K T2 hI2 (fun b => ((hp1 b).trans (hp2 b)).mono (by decide) (by decide)) hpc2
  | succ c ih =>
    intro m S hI hpc h6 h7 hmc K
    refine cop (.subsi 6#5 6#5 1#12) 0x74cc hI hpc (fun T1 hI1 hp1 hpc1 he1 => ?_)
    refine cbt 0x74d0 0x732c .GE 0xfffffffffffffe5c#64 hI1 hpc1 (fun b => by
        rw [he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, ge_imm _ _ (by omega) (by decide)]
        simp) (fun T2 hI2 hp2 _ hpc2 => ?_)
    have p12 := fun b => (hp1 b).trans (hp2 b)
    have v6 : ∀ b, (T2 b).regs.read 6#5 = BitVec.ofNat 64 c := fun b => by
      rw [(hp2 b).regs 6#5 (by decide), he1 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).1, h6 b,
        ofNat_subk (c + 1) 1 (by decide) (by omega) (by omega)]
      simp
    refine cblk p732c 0x732c hI2 hpc2 (fun T3 hI3 hp3 hpc3 _ => ?_) (hdl := p732c_dec)
    rw [p732c_len] at hpc3
    refine cop (.subsi 7#5 7#5 1#12) 0x74c4 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
    have x7 : ∀ b, (T3 b).regs.read 7#5 = 0 - BitVec.ofNat 64 m := fun b =>
      (((p12 b).trans (hp3 b)).regs 7#5 (by decide)).trans (h7 b)
    refine cbn 0x74c8 .GT 0xfffffffffffffdec#64 hI4 hpc4 (fun b => by
        rw [he4 b, (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).2, x7 b]; exact gt_negm m (by omega))
      (fun T5 hI5 hp5 _ hpc5 => ?_)
    have p15 := fun b => (((p12 b).trans (hp3 b)).trans (hp4 b)).trans (hp5 b)
    refine ih (m + 1) T5 hI5 hpc5
      (fun b => ((((hp3 b).trans (hp4 b)).trans (hp5 b)).regs 6#5 (by decide)).trans (v6 b))
      (fun b => by
        rw [(hp5 b).regs 7#5 (by decide), he4 b, (v_subsi _ 7#5 7#5 1#12 (by decide) (by decide)).1, x7 b,
          neg_step m (by omega)])
      (by omega)
      (fun T hT hpT hpcT => K T hT (fun b => ((p15 b).trans (hpT b)).mono (by decide) (by decide)) hpcT)

end

end Q794O
end

section
/-!
# q794 open kernel: `open_tail` (`0x1007234`): the three tails and the dispatch
-/

open Arm64 ChachaPolyCt Q772 Poly1305Boringssl ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

section
variable {k : State → State} {C : Ctx}

theorem AtM.toS {w : Nat} {S T : Bool → State} {D VD : List (BitVec 5)} (A : AtM C w S) (hI : I C T)
    (hp : ∀ b, Pure D VD (S b) (T b)) (hs : ∀ b, HSs (Acc C b (C.P.n / 16)) (T b))
    (h0 : (0#5 : BitVec 5) ∉ D := by decide) (h1 : (1#5 : BitVec 5) ∉ D := by decide)
    (h2 : (2#5 : BitVec 5) ∉ D := by decide) (h5 : (5#5 : BitVec 5) ∉ D := by decide)
    (hok : HxOk D VD = true := by decide) : AtS C w T :=
  ⟨hI, fun b => ((hp b).regs _ h0).trans (A.x0 b), fun b => ((hp b).regs _ h1).trans (A.x1 b),
    fun b => ((hp b).regs _ h2).trans (A.x2 b), fun b => ((hp b).regs _ h5).trans (A.x5 b),
    fun b => (A.hx b).keep (hp b).keep hok, hs, fun b => by rw [(hp b).mem]; exact A.fr b, A.w16, A.wn⟩

/-- `open_tail_64` at `0x10077f4`. -/
theorem t64 (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtM C w S) (hpc : ∀ b, (S b).pc = pcOf 0x77f4)
    (h4 : ∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16)) (hr : C.P.n - w ≤ 64) :
    Reach k C.E S (TagPost C) := by
  have hn := nlt C
  have hw16 := A.w16
  have hwn := A.wn
  refine cblk p77f4 0x77f4 A.inv hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p77f4_dec)
  rw [p77f4_len] at hpc1
  refine cop (.movz 6#5 10#16) 0x7810 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cop (.sub 6#5 6#5 4#5) 0x7814 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  refine tl_p1 tl64 (10 - (C.P.n - w) / 16) T3 hI3 hpc3 (fun b => ?_) (by omega) (by omega)
    (fun T4 hI4 hp4 hpc4 h6 => ?_)
  · rw [he3 b, v_sub _ 6#5 6#5 4#5 (by decide) (by decide) (by decide), (hp2 b).regs 4#5 (by decide), he2 b,
      v_movz _ 6#5 10#16 (by decide), (hp1 b).regs 4#5 (by decide), h4 b]
    rw [show (10#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 10 from rfl,
      ofNat_sub_ofNat _ _ (by omega) (by omega)]
  have p14 := fun b => (p13 b).trans (hp4 b)
  refine tl_p2 tl64 w (C.P.n / 16) (by omega) ((C.P.n - w) / 16) 0 (w / 16) T4 hI4 hpc4
    (fun b => ((p14 b).regs 4#5 (by decide)).trans (h4 b)) h6 (by omega)
    (fun b => ((p14 b).regs 3#5 (by decide)).trans ((A.x3 b).trans (by congr 2; omega))) (by omega) (by omega)
    (fun b => by rw [(p14 b).mem]; exact A.fr b) (fun b => (A.hs b).keep (p14 b).keep)
    (fun b => (A.hx b).keep (p14 b).keep) (fun T5 hI5 hp5 hpc5 _ hH5 => ?_)
  refine cblk p792c 0x792c hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p792c_dec)
  rw [p792c_len] at hpc6
  exact tailS hfr (A.toS hI6 (fun b => ((p14 b).trans ((hp5 b).trans (hp6 b)))) (fun b => (hH5 b).keep (hp6 b).keep))
    hpc6


/-- `open_tail_128` at `0x10075cc`. -/
theorem t128 (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtM C w S) (hpc : ∀ b, (S b).pc = pcOf 0x75cc)
    (h4 : ∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16)) (hr1 : 64 < C.P.n - w)
    (hr : C.P.n - w ≤ 128) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  have hw16 := A.w16
  have hwn := A.wn
  refine cblk p75cc 0x75cc A.inv hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p75cc_dec)
  rw [p75cc_len] at hpc1
  refine cop (.movz 6#5 10#16) 0x7608 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cop (.sub 6#5 6#5 4#5) 0x760c hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  refine tl_p1 tl128 (10 - (C.P.n - w) / 16) T3 hI3 hpc3 (fun b => ?_) (by omega) (by omega)
    (fun T4 hI4 hp4 hpc4 h6 => ?_)
  · rw [he3 b, v_sub _ 6#5 6#5 4#5 (by decide) (by decide) (by decide), (hp2 b).regs 4#5 (by decide), he2 b,
      v_movz _ 6#5 10#16 (by decide), (hp1 b).regs 4#5 (by decide), h4 b]
    rw [show (10#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 10 from rfl,
      ofNat_sub_ofNat _ _ (by omega) (by omega)]
  have p14 := fun b => (p13 b).trans (hp4 b)
  refine tl_p2 tl128 w (C.P.n / 16) (by omega) ((C.P.n - w) / 16) 0 (w / 16) T4 hI4 hpc4
    (fun b => ((p14 b).regs 4#5 (by decide)).trans (h4 b)) h6 (by omega)
    (fun b => ((p14 b).regs 3#5 (by decide)).trans ((A.x3 b).trans (by congr 2; omega))) (by omega) (by omega)
    (fun b => by rw [(p14 b).mem]; exact A.fr b) (fun b => (A.hs b).keep (p14 b).keep)
    (fun b => (A.hx b).keep (p14 b).keep) (fun T5 hI5 hp5 hpc5 _ hH5 => ?_)
  refine cblk p77ac 0x77ac hI5 hpc5 (fun T6 hI6 hp6 hpc6 _ => ?_) (hdl := p77ac_dec)
  rw [p77ac_len] at hpc6
  have p16 := fun b => (p14 b).trans ((hp5 b).trans (hp6 b))
  refine st64 0x77d4 p77d8 rfl (by decide) p77d8_dec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) w (by omega) hI6 hpc6
    (fun b => ((p16 b).regs _ (by decide)).trans (A.x0 b)) (fun b => ((p16 b).regs _ (by decide)).trans (A.x1 b))
    (fun b => by rw [(p16 b).mem]; exact A.fr b) (fun T7 hI7 hk7 hpc7 y0 y1 f7 => ?_)
  refine cop (.subi 2#5 2#5 64#12) 0x77ec hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
  refine cb 0x77f0 0x7940 0x150#64 hI8 hpc8 (fun T9 hI9 hp9 _ hpc9 => ?_)
  have k79 := fun b => (hk7 b).trans ((hp8 b).trans (hp9 b)).keep
  have k19 := fun b => (p16 b).keep.trans (k79 b)
  have p89 := fun b => (hp8 b).trans (hp9 b)
  refine tailS hfr ⟨hI9, fun b => ((p89 b).regs _ (by decide)).trans (y0 b),
    fun b => ((p89 b).regs _ (by decide)).trans (y1 b), fun b => ?_,
    fun b => ((k19 b).regs _ (by decide)).trans (A.x5 b), fun b => (A.hx b).keep (k19 b),
    fun b => (hH5 b).keep ((hp6 b).keep.trans (k79 b)), fun b => by rw [(p89 b).mem]; exact f7 b,
    by omega, by omega⟩ hpc9
  rw [(hp9 b).regs _ (by decide), he8 b, v_subi _ 2#5 2#5 64#12 (by decide) (by decide), (hk7 b).regs _ (by decide),
    (p16 b).regs _ (by decide), A.x2 b, ofNat_subk _ _ (by decide) (by omega) (by omega)]
  congr 1 <;> omega

/-- `open_tail_192` at `0x100724c`. -/
theorem t192 (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtM C w S) (hpc : ∀ b, (S b).pc = pcOf 0x724c)
    (h4 : ∀ b, (S b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16)) (hr1 : 128 < C.P.n - w)
    (hr : C.P.n - w < 192) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  have hw16 := A.w16
  have hwn := A.wn
  refine cblk p724c 0x724c A.inv hpc (fun T1 hI1 hp1 hpc1 _ => ?_) (hdl := p724c_dec)
  rw [p724c_len] at hpc1
  refine cop (.movz 7#5 10#16) 0x72a0 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cop (.subs 6#5 7#5 4#5) 0x72a4 hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  refine cop (.csel 7#5 7#5 4#5 .LE) 0x72a8 hI3 hpc3 (fun T4 hI4 hp4 hpc4 he4 => ?_)
  refine cop (.sub 4#5 4#5 7#5) 0x72ac hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  have z4 : ∀ b, (T2 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16) := fun b =>
    (((hp1 b).trans (hp2 b)).regs _ (by decide)).trans (h4 b)
  have z7 : ∀ b, (T2 b).regs.read 7#5 = BitVec.ofNat 64 10 := fun b => by
    rw [he2 b, v_movz _ 7#5 10#16 (by decide)]; rfl
  have s3 := fun b => v_subs (T2 b) 6#5 7#5 4#5 (by decide) (by decide) (by decide)
  have zA : ∀ b, (T4 b).regs.read 7#5 = BitVec.ofNat 64 (min 10 ((C.P.n - w) / 16)) := fun b => by
    rw [he4 b, v_csel _ 7#5 7#5 4#5 .LE (by decide) (by decide) (by decide), (hp3 b).regs 7#5 (by decide),
      (hp3 b).regs 4#5 (by decide), z7 b, z4 b, he3 b, (s3 b).2, z7 b, z4 b,
      cond_le _ _ (by rw [toNat_ofNat_lt _ (by omega)]; omega) (by rw [toNat_ofNat_lt _ (by omega)]; omega),
      toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)]
    by_cases h : 10 ≤ (C.P.n - w) / 16
    · simp only [h, decide_true, if_true]; congr 1; omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false]; congr 1; omega
  have z6 : ∀ b, (T5 b).regs.read 6#5 = BitVec.ofNat 64 10 - BitVec.ofNat 64 ((C.P.n - w) / 16) := fun b => by
    rw [((hp4 b).trans (hp5 b)).regs 6#5 (by decide), he3 b, (s3 b).1, z7 b, z4 b]
  have z4' : ∀ b, (T5 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16 - min 10 ((C.P.n - w) / 16)) :=
    fun b => by
      rw [he5 b, v_sub _ 4#5 4#5 7#5 (by decide) (by decide) (by decide), zA b, (hp4 b).regs 4#5 (by decide),
        (hp3 b).regs 4#5 (by decide), z4 b, ofNat_sub_ofNat _ _ (by omega) (by omega)]
  refine ccbn 0x72b0 false 7#5 0x7c#64 (BitVec.ofNat 64 (min 10 ((C.P.n - w) / 16))) hI5 hpc5
    (fun b => ((hp5 b).regs _ (by decide)).trans (zA b)) (by rw [ofNat_beq0 _ (by omega)]; simp; omega)
    (fun T6 hI6 hp6 _ hpc6 => ?_)
  have P := fun b => ((((hp1 b).trans (hp2 b)).trans (hp3 b)).trans ((hp4 b).trans (hp5 b))).trans (hp6 b)
  refine lC w (w / 16 + min 10 ((C.P.n - w) / 16)) (by omega) _ (min 10 ((C.P.n - w) / 16)) (w / 16) T6 hI6 hpc6
    (fun b => (((hp5 b).trans (hp6 b)).regs _ (by decide)).trans (zA b)) (by omega) (by omega)
    (fun b => ((P b).regs 3#5 (by decide)).trans ((A.x3 b).trans (by congr 2; omega))) rfl (by omega)
    (fun b => ((hp6 b).regs _ (by decide)).trans (z6 b)) (fun b => by rw [(P b).mem]; exact A.fr b)
    (fun b => (A.hs b).keep (P b).keep) (fun b => (A.hx b).keep (P b).keep)
    (fun T7 hI7 hp7 hpc7 h3 hH h7 h6 => ?_)
  have P7 := fun b => (P b).trans (hp7 b)
  have x4 : ∀ b, (T7 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16 - min 10 ((C.P.n - w) / 16)) := fun b =>
    (((hp6 b).trans (hp7 b)).regs 4#5 (by decide)).trans (z4' b)
  -- the extra rounds, then the leftover blocks
  have K2 : ∀ T, I C T → (∀ b, Pure [6#5, 7#5] VDL (T7 b) (T b)) → (∀ b, (T b).pc = pcOf 0x74d4) →
      Reach k C.E T (TagPost C) := by
    intro T8 hI8 hp8 hpc8
    have P8 := fun b => (P7 b).trans (hp8 b)
    refine hloop 0x74d4 0x7558 0x84#64 0xffffffffffffff80#64 w (C.P.n / 16) (by omega)
      (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide)
      ((C.P.n - w) / 16 - min 10 ((C.P.n - w) / 16)) (w / 16 + min 10 ((C.P.n - w) / 16)) T8 hI8 hpc8
      (fun b => ((hp8 b).regs _ (by decide)).trans (x4 b)) (fun b => ((hp8 b).regs _ (by decide)).trans (h3 b))
      (by omega) (by omega) (fun b => by rw [(P8 b).mem]; exact A.fr b) (fun b => (hH b).keep (hp8 b).keep)
      (fun b => (A.hx b).keep (P8 b).keep) (fun T9 hI9 hp9 hpc9 _ hH9 => ?_)
    refine cblk p7558 0x7558 hI9 hpc9 (fun T10 hI10 hp10 hpc10 _ => ?_) (hdl := p7558_dec)
    rw [p7558_len] at hpc10
    have P10 := fun b => (P8 b).trans ((hp9 b).trans (hp10 b))
    refine st64 0x7594 p7598 rfl (by decide) p7598_dec (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide) w (by omega) hI10 hpc10
      (fun b => ((P10 b).regs _ (by decide)).trans (A.x0 b)) (fun b => ((P10 b).regs _ (by decide)).trans (A.x1 b))
      (fun b => by rw [(P10 b).mem]; exact A.fr b) (fun T11 hI11 hk11 hpc11 y0 y1 f11 => ?_)
    refine st64 0x75ac p75b0 rfl (by decide) p75b0_dec (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide) (w + 64) (by omega) hI11 hpc11 y0 y1 f11
      (fun T12 hI12 hk12 hpc12 u0 u1 f12 => ?_)
    refine cop (.subi 2#5 2#5 128#12) 0x75c4 hI12 hpc12 (fun T13 hI13 hp13 hpc13 he13 => ?_)
    refine cb 0x75c8 0x7940 0x378#64 hI13 hpc13 (fun T14 hI14 hp14 _ hpc14 => ?_)
    have p14 := fun b => (hp13 b).trans (hp14 b)
    have k1014 := fun b => ((hk11 b).trans (hk12 b)).trans (p14 b).keep
    have k014 := fun b => (P10 b).keep.trans (k1014 b)
    refine tailS hfr ⟨hI14, fun b => ((p14 b).regs _ (by decide)).trans ((u0 b).trans (by rw [Nat.add_assoc])),
      fun b => ((p14 b).regs _ (by decide)).trans ((u1 b).trans (by rw [Nat.add_assoc])), fun b => ?_,
      fun b => ((k014 b).regs _ (by decide)).trans (A.x5 b), fun b => (A.hx b).keep (k014 b),
      fun b => ?_, fun b => by rw [(p14 b).mem, show w + (64 + 64) = w + 64 + 64 by omega]; exact f12 b,
      by omega, by omega⟩ hpc14
    · rw [(hp14 b).regs _ (by decide), he13 b, v_subi _ 2#5 2#5 128#12 (by decide) (by decide),
        ((hk11 b).trans (hk12 b)).regs _ (by decide), (P10 b).regs _ (by decide), A.x2 b,
        ofNat_subk _ _ (by decide) (by omega) (by omega)]
      congr 1 <;> omega
    · exact (hH9 b).keep ((hp10 b).keep.trans (k1014 b))
  by_cases h10 : (C.P.n - w) / 16 ≤ 10
  · exact lD (10 - (C.P.n - w) / 16) 0 T7 hI7 hpc7
      (fun b => by rw [h6 b, ofNat_sub_ofNat _ _ (by omega) (by omega)]) (fun b => by rw [h7 b]; rfl) (by omega) K2
  · have e11 : (C.P.n - w) / 16 = 11 := by omega
    refine cop (.subsi 6#5 6#5 1#12) 0x74cc hI7 hpc7 (fun T8 hI8 hp8 hpc8 he8 => ?_)
    refine cbn 0x74d0 .GE 0xfffffffffffffe5c#64 hI8 hpc8 (fun b => by
        rw [he8 b, (v_subsi _ 6#5 6#5 1#12 (by decide) (by decide)).2, h6 b, e11]
        exact ge_negm 1 (by omega)) (fun T9 hI9 hp9 _ hpc9 => ?_)
    exact K2 T9 hI9 (fun b => ((hp8 b).trans (hp9 b)).mono (by decide) (by decide)) hpc9

/-- `open_tail` at `0x1007234`: fewer than 192 bytes left, hash at `x3 = x1`. -/
theorem otail (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10) {w : Nat} {S : Bool → State}
    (A : AtM C w S) (hpc : ∀ b, (S b).pc = pcOf 0x7234) (hr : C.P.n - w < 192) : Reach k C.E S (TagPost C) := by
  have hn := nlt C
  have hw16 := A.w16
  have hwn := A.wn
  by_cases hz : C.P.n - w = 0
  · refine ccbt 0x7234 0x7a30 false 2#5 0x7fc#64 (BitVec.ofNat 64 0) A.inv hpc
      (fun b => (A.x2 b).trans (by rw [hz])) rfl (fun T1 hI1 hp1 _ hpc1 => ?_)
    refine final hfr hI1 hpc1 (fun b => ((hp1 b).regs 5#5 (by decide)).trans (A.x5 b)) (fun b => ?_)
      (fun b => (A.hx b).keep (hp1 b).keep)
    rw [acc_ct, if_pos (by omega), show C.P.n / 16 = w / 16 by omega]; exact (A.hs b).keep (hp1 b).keep
  refine ccbn 0x7234 false 2#5 0x7fc#64 (BitVec.ofNat 64 (C.P.n - w)) A.inv hpc A.x2
    (by rw [ofNat_beq0 _ (by omega)]; simpa using hz) (fun T1 hI1 hp1 _ hpc1 => ?_)
  refine cop (.ubfm 4#5 2#5 4 63) 0x7238 hI1 hpc1 (fun T2 hI2 hp2 hpc2 he2 => ?_)
  refine cop (.cmpi 2#5 64#12) 0x723c hI2 hpc2 (fun T3 hI3 hp3 hpc3 he3 => ?_)
  have p13 := fun b => ((hp1 b).trans (hp2 b)).trans (hp3 b)
  have x2 : ∀ b, (T2 b).regs.read 2#5 = BitVec.ofNat 64 (C.P.n - w) := fun b =>
    (((hp1 b).trans (hp2 b)).regs _ (by decide)).trans (A.x2 b)
  have x4 : ∀ b, (T3 b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16) := fun b => by
    rw [(hp3 b).regs _ (by decide), he2 b]
    exact v_ubfm4 _ _ (by omega) (((hp1 b).regs _ (by decide)).trans (A.x2 b))
  have A3 : AtM C w T3 := ⟨hI3, fun b => ((p13 b).regs _ (by decide)).trans (A.x0 b),
    fun b => ((p13 b).regs _ (by decide)).trans (A.x1 b), fun b => ((p13 b).regs _ (by decide)).trans (A.x2 b),
    fun b => ((p13 b).regs _ (by decide)).trans (A.x3 b), fun b => ((p13 b).regs _ (by decide)).trans (A.x5 b),
    fun b => (A.hx b).keep (p13 b).keep, fun b => (A.hs b).keep (p13 b).keep,
    fun b => by rw [(p13 b).mem]; exact A.fr b, A.w16, A.wn⟩
  have ps : ∀ b, (T3 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((64#12).zeroExtend 64) :=
    fun b => by rw [he3 b]; exact (v_cmpi _ 2#5 64#12 (by decide)).trans (congrArg (Poly.cmpf · _) (x2 b))
  have mv : ∀ {T : Bool → State} {D : List (BitVec 5)}, (∀ b, Pure D [] (T3 b) (T b)) →
      (0#5 : BitVec 5) ∉ D → (1#5 : BitVec 5) ∉ D → (2#5 : BitVec 5) ∉ D → (3#5 : BitVec 5) ∉ D →
      (4#5 : BitVec 5) ∉ D → (5#5 : BitVec 5) ∉ D → HxOk D [] = true → HsOk D = true → I C T →
      AtM C w T ∧ ∀ b, (T b).regs.read 4#5 = BitVec.ofNat 64 ((C.P.n - w) / 16) :=
    fun hp h0 h1 h2 h3 h4 h5 hok hsk hI =>
      ⟨⟨hI, fun b => ((hp b).regs _ h0).trans (A3.x0 b), fun b => ((hp b).regs _ h1).trans (A3.x1 b),
        fun b => ((hp b).regs _ h2).trans (A3.x2 b), fun b => ((hp b).regs _ h3).trans (A3.x3 b),
        fun b => ((hp b).regs _ h5).trans (A3.x5 b), fun b => (A3.hx b).keep (hp b).keep hok,
        fun b => (A3.hs b).keep (hp b).keep hsk, fun b => by rw [(hp b).mem]; exact A3.fr b, A.w16, A.wn⟩,
        fun b => ((hp b).regs _ h4).trans (x4 b)⟩
  by_cases h64 : C.P.n - w ≤ 64
  · refine cbt 0x7240 0x77f4 .LE 0x5b4#64 hI3 hpc3
      (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using h64) (fun T4 hI4 hp4 _ hpc4 => ?_)
    obtain ⟨A4, x44⟩ := mv hp4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hI4
    exact t64 hfr A4 hpc4 x44 h64
  refine cbn 0x7240 .LE 0x5b4#64 hI3 hpc3
    (fun b => by rw [ps b, le_imm _ _ (by omega) (by decide)]; simpa using h64) (fun T4 hI4 hp4 _ hpc4 => ?_)
  refine cop (.cmpi 2#5 128#12) 0x7244 hI4 hpc4 (fun T5 hI5 hp5 hpc5 he5 => ?_)
  have ps5 : ∀ b, (T5 b).pstate = Poly.cmpf (BitVec.ofNat 64 (C.P.n - w)) ((128#12).zeroExtend 64) :=
    fun b => by
      rw [he5 b]
      exact (v_cmpi _ 2#5 128#12 (by decide)).trans (congrArg (Poly.cmpf · _)
        (((hp4 b).regs _ (by decide)).trans (A3.x2 b)))
  by_cases h128 : C.P.n - w ≤ 128
  · refine cbt 0x7248 0x75cc .LE 0x384#64 hI5 hpc5
      (fun b => by rw [ps5 b, le_imm _ _ (by omega) (by decide)]; simpa using h128) (fun T6 hI6 hp6 _ hpc6 => ?_)
    obtain ⟨A6, x46⟩ := mv (fun b => ((hp4 b).trans (hp5 b)).trans (hp6 b)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hI6
    exact t128 hfr A6 hpc6 x46 (by omega) h128
  refine cbn 0x7248 .LE 0x384#64 hI5 hpc5
    (fun b => by rw [ps5 b, le_imm _ _ (by omega) (by decide)]; simpa using h128) (fun T6 hI6 hp6 _ hpc6 => ?_)
  obtain ⟨A6, x46⟩ := mv (fun b => ((hp4 b).trans (hp5 b)).trans (hp6 b)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hI6
  exact t192 hfr A6 hpc6 x46 (by omega) hr

end

end Q794O
end

section
/-!
# q794 open kernel: closing (`leaf_finish` for low-half vector registers)
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

theorem leafL {k : State → State} {E : Bool → State} {sec : Secrets} {stackLo : BitVec 64}
    {sh : PlainShape} {extra : Bool → State → Prop}
    (hlow : LowEq sec (E false) (E true))
    (himg : ∀ b, ImageLoaded (E b)) (hrun : ∀ b, (E b).status = .Running)
    (hpre : ∀ b, PlainPre sec stackLo sh (E b))
    (hr : Reach k E E (fun T => ∀ b, RetL (Foot sh stackLo (E b).sp) (E b) (T b) ∧ extra b (T b))) :
    ∃ s₁' s₂' tr₁ tr₂, Runs k (E false) (E false) s₁' tr₁ ∧
      Runs k (E true) (E true) s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
      ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ _ : Unit, LowEq (plainSecOut sec stackLo sh (fun _ => False) (E false)) s₁' s₂' ∧
        (s₁'.dit = (E false).dit ∧ PlainPost stackLo sh (E false) s₁' ∧ extra false s₁') ∧
        (s₂'.dit = (E true).dit ∧ PlainPost stackLo sh (E true) s₂' ∧ extra true s₂') := by
  obtain ⟨tr, T, hrt, hcl, hq⟩ := hr (fun _ => Nat.le_refl _)
  have hf := fun b => (hq b).1
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hlow
  have mm : ∀ b (a), (T b).mem.perm a = (E b).mem.perm a ∧ (T b).mem.vmMeta a = (E b).mem.vmMeta a :=
    fun b a => ⟨(hf b).mem.perm a, (hf b).mem.vm a⟩
  have img : ∀ b, ImageLoaded (T b) := by
    intro b
    obtain ⟨-, -, -, -, -, -, -, -, hrw, -, hgot, hst⟩ := hpre b
    refine imageLoaded_of (himg b) (hf b).mem (fun x hx => ?_) (fun x hx => ?_)
    · rcases hx with ⟨y, hy, hx⟩ | hx
      · exact fun h => hgot y hy x hx (Q794.got_frozen x h)
      · exact fun h => (hst.2.2 x hx).2 (Q794.got_img x h)
    · rcases hx with ⟨y, hy, hx⟩ | hx
      · exact hrw y hy x hx
      · exact (hst.2.2 x hx).1
  have post : ∀ b, PlainPost stackLo sh (E b) (T b) := by
    intro b
    refine ⟨⟨(hf b).status.trans (hrun b), (hf b).pc, (hf b).sp,
        fun i h _ => (hf b).regs i (by omega),
        fun i h h' => (hf b).vlo i h h'⟩,
      fun a ha => ⟨(mm b a).1, (mm b a).2, (hf b).mem.rd a ha⟩,
      fun a _ => mm b a, (hf b).os, (hf b).tp, (hf b).dit⟩
  refine ⟨T false, T true, tr, tr, hrt false, hrt true, ctTraceEquiv_of_clean hcl, img false,
    img true, (), ?_, ⟨(hf false).dit, post false, (hq false).2⟩,
    ⟨(hf true).dit, post true, (hq true).2⟩⟩
  have h30 : (E false).regs.read 30 = (E true).regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre false
    exact lreg 30 h
  have hsp : (E false).sp = (E true).sp := lsp
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [plainSecOut, Secrets.afterCall] at hi
    by_cases h18 : i.toNat ≤ 18
    · exact absurd (Or.inr ⟨h18, fun h => h⟩) hi
    · rw [(hf false).regs i (by omega), (hf true).regs i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [plainSecOut, Secrets.afterCall] at hi
    have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
    rw [(hf false).vlo i h8.1 h8.2, (hf true).vlo i h8.1 h8.2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [(mm false a).1, (mm true a).1]; exact lperm a
  · rw [(mm false a).2, (mm true a).2]; exact lvm a
  · have h0 : ¬ Foot sh stackLo (E false).sp a := fun h => ha (Or.inr h)
    have h1 : ¬ Foot sh stackLo (E true).sp a := hsp ▸ h0
    rw [(hf false).mem.rd a h0, (hf true).mem.rd a h1]
    exact lmem a (fun h => ha (Or.inl h))
  · rw [(hf false).sp, (hf true).sp]; exact lsp
  · rw [(hf false).pc, (hf true).pc]; exact h30
  · rw [(hf false).tp, (hf true).tp]; exact ltp
  · rw [(hf false).fpsr, (hf true).fpsr]; exact lfpsr
  · rw [(hf false).dit, (hf true).dit]; exact ldit
  · rw [(hf false).excl, (hf true).excl]; exact lexcl
  · rw [(hf false).status, (hf true).status]; exact lst
  · rw [(hf false).os, (hf true).os]; exact los

end Q794O
end

section
/-!
# q794 open kernel: `ChachaPolyCt.kernelOpenOk`
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794O

/-- The 64 rodata bytes the kernel loads from `0x1000400`. -/
theorem rod400 (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 64) :
    IsReadable s.mem (0x1000400#64 + BitVec.ofNat 64 i) := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x400 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x400 + i)
      = 0x1000400#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e] at this
  have rp : (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel
  exact ⟨⟨_, this.1, rp⟩, this.2.1⟩

theorem returnSites_open : returnSites kernelOpenAddr = [0x10043f8#64] := by decide +kernel

section
variable {k : State → State} {C : Ctx}

/-- From `0x1006bd8` (after the prologue) to the tag. -/
theorem body (hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10)
    (himg : ∀ b, ImageLoaded (C.E b)) {S : Bool → State} (hI : I C S) (hpc : ∀ b, (S b).pc = pcOf 0x6bd8)
    (hA : Args C S) (hm : ∀ b, (S b).mem = C.M1 b) : Reach k C.E S (TagPost C) :=
  setup himg hI hpc hA hm (fun _ hI' hpc' hA' hR h128 => o128 hfr hI' hpc' hA' hR h128)
    (fun _ hI' hpc' hA' hR _ => keyBig hI' hpc' hA' hR
      (fun T hpcT AT => mloop hfr (fun _ _ A hpcA hr => otail hfr A hpcA hr) _ 0 T rfl AT hpcT))

end

end Q794O

open Arm64 ChachaPolyCt Q772 Q772.Poly Q794O Poly1305Boringssl ChachaPolyBoringssl in
theorem Q794O.kernelOpenOk (k : State → State) : KernelOpenOk (kernelProgram k) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hsp1, hra1, ⟨hpre1, kp1⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, kp2⟩⟩ := h2
  obtain ⟨E, hE⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hE]; rfl
  have E2 : E true = s2 := by rw [hE]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hiE : ∀ b, ImageLoaded (E b) := @both (fun s => ImageLoaded s) hi1 hi2
  have hlowE : LowEq p.sec (E false) (E true) := by rw [E1, E2]; exact hlow
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hrun : ∀ b, (E b).status = .Running := @both (fun s => s.status = .Running) hrun1 hrun2
  have hdit : ∀ b, (E b).dit = true := @both (fun s => s.dit = true) hdit1 hdit2
  obtain ⟨SP, hSPd⟩ : ∃ SP, SP = s1.sp := ⟨_, rfl⟩
  have hsp : ∀ b, (E b).sp = SP :=
    @both (fun s => s.sp = SP) hSPd.symm (by rw [hSPd]; exact hlow.2.2.2.2.2.2.2.1.symm)
  have hpc : ∀ b, (E b).pc = kernelOpenAddr :=
    @both (fun s => s.pc = kernelOpenAddr) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (kShape 48 p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (kShape 48 p) s) hpre1 hpre2
  have kp : ∀ b, KPre 48 p (E b) := @both (fun s => KPre 48 p s) kp1 kp2
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = s1.regs.read 30 :=
    @both (fun s => s.regs.read 30 = s1.regs.read 30) rfl h30
  have ra : RA E := fun b => by
    rw [hra b]; rw [returnSites_open] at hra1; exact List.mem_singleton.mp hra1
  obtain ⟨hio, hdj, -, hnl, hadl⟩ := kp1
  -- shape facts
  have bnd : ∀ x ∈ (kShape 48 p).ins ++ (kShape 48 p).outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    exact h
  have mi : (p.arg.inp, p.arg.n) ∈ (kShape 48 p).ins := by simp [kShape]
  have ma : (p.arg.ad, p.arg.adLen) ∈ (kShape 48 p).ins := by simp [kShape]
  have mo : (p.arg.out, p.arg.n) ∈ (kShape 48 p).outs := by simp [kShape]
  have md : (p.arg.data, 48) ∈ (kShape 48 p).outs := by simp [kShape]
  have hrd : ∀ b, ∀ x ∈ (kShape 48 p).ins, ∀ a, InBuf x a → IsReadable (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hrwo : ∀ b, ∀ x ∈ (kShape 48 p).outs, ∀ a, InBuf x a → IsRw (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hnstk : ∀ x ∈ (kShape 48 p).ins ++ (kShape 48 p).outs, ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo SP a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hstko : StackOk p.stackLo 1024 (E false) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre false
    exact h
  have hneed : p.stackLo.toNat + 1024 ≤ SP.toNat := by rw [← hsp false]; exact hstko.1
  have hspHi : SP.toNat ≤ 2 ^ 48 := by rw [← hsp false]; exact hstko.2.1
  have hstk : ∀ b a, stackBelow p.stackLo SP a → IsRw (E b).mem a := fun b a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
    have h2 := h.2.2; rw [hsp] at h2; exact (h2 a ha).1
  have hal : SP.toNat % 16 = 0 := by rw [hSPd]; exact hsp1
  have hS80 : (SP - 80#64).toNat = SP.toNat - 80 := by
    rw [BitVec.toNat_sub]; simp; omega
  have frStk : ∀ a, InRange (SP - 80#64) 80 a → stackBelow p.stackLo SP a := fun a ha => by
    unfold InRange at ha; unfold stackBelow; rw [hS80] at ha; omega
  have xr : ∀ b (i : Nat) (h : i < 6),
      (E b).regs.read (BitVec.ofNat 5 i) = (kShape 48 p).args[i]'(by simp [kShape]; omega) :=
    fun b i h => (pre b).1.1 i _ (by omega)
  let P : Pub := ⟨p.arg.out, p.arg.inp, p.arg.n, p.arg.ad, p.arg.adLen, p.arg.data, SP⟩
  let A : BitVec 64 → Prop := Foot (kShape 48 p) p.stackLo SP
  have goalR : Reach k E E (fun T => ∀ b, RetL (Foot (kShape 48 p) p.stackLo (E b).sp) (E b) (T b) ∧
      (fun (b : Bool) (s : State) => readBytes s.mem p.arg.data 16 =
        aeadTag (readBytes (E b).mem p.arg.data 32) (readBytes (E b).mem (p.arg.data + 36#64) 12)
          (readBytes (E b).mem p.arg.ad p.arg.adLen) (readBytes (E b).mem p.arg.inp p.arg.n)) b (T b)) := by
    refine pro (k := k) ra SP (fun b => hpc b) (fun b => ⟨code_of_loaded (hiE b), hrun b, hdit b⟩) hsp hal
      (by omega) (fun b i hi => hstk b _ (frStk _ ?_)) (fun S hpcS hP => ?_)
    · show InRange (SP - 80#64) 80 (SP - 80#64 + BitVec.ofNat 64 i)
      unfold InRange
      rw [toNat_add_of _ _ (by rw [hS80]; have := SP.isLt; omega), hS80]
      omega
    have env : ∀ b, Env P A (E b) (S b).mem := fun b =>
      { code := code_of_loaded (hiE b)
        aRw := fun a ha => by
          rcases ha with ⟨x, hx, ha⟩ | ha
          · exact hrwo b x hx a ha
          · exact hstk b a ha
        outA := fun a ha => Or.inl ⟨_, mo, ha⟩
        dataA := fun a ha => Or.inl ⟨_, md, ha⟩
        frameA := fun a ha => Or.inr (frStk a ha)
        w1 := by have := (hP b).w; rw [hsp b] at this; exact this
        rdInp := fun a ha => hrd b _ mi a ha
        rdAd := fun a ha => hrd b _ ma a ha
        rdRo := fun i hi => rod400 _ (hiE b) i hi
        bOut := (bnd _ (List.mem_append_right _ mo)).2
        bInp := (bnd _ (List.mem_append_left _ mi)).2
        bAd := (bnd _ (List.mem_append_left _ ma)).2
        bData := (bnd _ (List.mem_append_right _ md)).2
        nLt := by show p.arg.n < 2 ^ 38 - 64; omega
        adLt := hadl
        spLo := by show 1024 ≤ SP.toNat; omega
        spHi := hspHi
        spAl := hal
        dataNotOut := fun a ha => hdj (p.arg.out, p.arg.n) (by simp [kShape]) a ha
        dataNotFrame := fun a ha hf => hnstk _ (List.mem_append_right _ md) a ha (frStk a hf)
        outNotFrame := fun a ha hf => hnstk _ (List.mem_append_right _ mo) a ha (frStk a hf)
        inpNotFrame := fun a ha hf => hnstk _ (List.mem_append_left _ mi) a ha (frStk a hf)
        adNotFrame := fun a ha hf => hnstk _ (List.mem_append_left _ ma) a ha (frStk a hf)
        dataNotInp := fun a ha => hdj (p.arg.inp, p.arg.n) (by simp [kShape]) a ha
        dataNotAd := fun a ha => hdj (p.arg.ad, p.arg.adLen) (by simp [kShape]) a ha
        io := hio
        ctr0 := (kp b).2.2.1
        status := hrun b
        dit := hdit b
        spE := hsp b }
    let C : Ctx := ⟨P, A, E, fun b => (S b).mem, env, ra⟩
    have hI : I C S := fun b =>
      ⟨(hP b).status.trans (hrun b), (hP b).dit.trans (hdit b), (hP b).tp, (hP b).fpsr, (hP b).excl,
        (hP b).os, (hP b).sp.trans (by rw [hsp b]), Wrote.refl _ _,
        fun i h1 h2 _ => (hP b).regs i (fun e => h2 (by rw [e]; rfl))⟩
    have hfr : ∀ b, FrameAt (C.M1 b) (C.P.sp0 - 80#64) (frameVals (C.E b)) 10 := fun b => by
      have := (hP b).fr; rw [hsp b] at this; exact this
    have hA : Args C S := fun b j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((hP b).regs _ (by decide)).trans (xr b 0 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 1 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 2 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 3 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 4 (by omega))
      · exact ((hP b).regs _ (by decide)).trans (xr b 5 (by omega))
    refine reach_mono (body (k := k) (C := C) hfr hiE hI hpcS hA (fun b => rfl)) fun T hT b => ⟨?_, (hT b).2⟩
    have R := (hT b).1
    refine ⟨R.pc, R.regs, R.sp, R.vlo, R.status, R.tp, R.fpsr, R.dit, R.excl, R.os, ?_⟩
    rw [hsp b]; exact R.mem
  have L := leafL (k := k) (extra := fun (b : Bool) (s : State) => readBytes s.mem p.arg.data 16 =
      aeadTag (readBytes (E b).mem p.arg.data 32) (readBytes (E b).mem (p.arg.data + 36#64) 12)
        (readBytes (E b).mem p.arg.ad p.arg.adLen) (readBytes (E b).mem p.arg.inp p.arg.n))
    hlowE hiE hrun pre goalR
  rw [← E1, ← E2]
  exact L
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → KernelOpenOk (kernelProgram k) :=
  fun k _ => Q794O.kernelOpenOk k
