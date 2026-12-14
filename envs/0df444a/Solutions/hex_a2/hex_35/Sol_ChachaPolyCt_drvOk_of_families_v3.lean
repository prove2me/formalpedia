-- Prove2me | solution 1 for ChachaPolyCt.drvOk_of_families_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:42:30.249937+00:00
-- url     : https://prove2.me/submissions/fa2324a1-c581-40ad-aef3-9e130e03cee0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_c4.hex_8f.Thm_ChachaPolyCt_DrvTok_cmd_new_v3
import Theorems.hex_35.hex_11.Thm_ChachaPolyCt_DrvTok_cmd_seal_v3
import Theorems.hex_23.hex_57.Thm_ChachaPolyCt_DrvTok_cmd_open_v3
import Theorems.hex_3c.hex_64.Thm_ChachaPolyCt_DrvTok_cmd_scatter_v3
import Theorems.hex_c7.hex_8d.Thm_ChachaPolyCt_DrvTok_cmd_gather_v3
import Theorems.hex_11.hex_cd.Thm_ChachaPolyCt_DrvTok_cmd_sealv_v3
import Theorems.hex_a1.hex_7b.Thm_ChachaPolyCt_DrvTok_cmd_openv_v3
import Theorems.hex_8c.hex_aa.Thm_ChachaPolyCt_DrvTok_cmd_openvd_v3
import Theorems.hex_2f.hex_1e.Thm_ChachaPolyCt_DrvTok_cmd_slotop_v3
import Theorems.hex_19.hex_d5.Thm_ChachaPolyCt_DrvTok_cmd_taglen_v3
import Theorems.hex_0b.hex_fb.Thm_ChachaPolyCt_DrvTok_cmd_query_v3
import Theorems.hex_5c.hex_16.Thm_ChachaPolyCt_DrvTok_cmd_err_v3
import Theorems.hex_98.hex_8e.Thm_ChachaPolyCt_DrvTok_cmd_clear_v3
import Definitions.hex_44.hex_d8.Def_ChachaPolyCt_Driver_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
section
section
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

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

end Q786

end
end

section
section
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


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

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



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

end Q786

namespace Q786

end Q786

end
end

section
section
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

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

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- Rewrite the current pair of states. -/
theorem _root_.ChachaPolyCt.DrvTok.TReach.congr {S' : Bool → State} (e : ∀ b, S b = S' b) (h : TReach k St S' Q) :
    TReach k St S Q := by
  have : S = S' := funext e
  subst this; exact h

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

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

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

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

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The stop of `StaysNested`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- A stop whose running states are in `main`, at or above `sp₀`. -/
def MainStop (St : State → Prop) (sp₀ : BitVec 64) : Prop :=
  ∀ u, St u → u.status = .Running → InMain u.pc ∨ sp₀.toNat < u.sp.toNat

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786

end
end

section
section
/-!
# q786: M17's `CtRun` from lockstep runs of the token (`drvOk_of_treach`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

/-- The token's secrets with the argument registers `x0`–`x2` public. -/
def secArgs (p : DrvArgs) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5) }

theorem bitvec5_cases (i : BitVec 5) (h : i.toNat < 3) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; exact BitVec.eq_of_toNat_eq h

/-- `strncmp(a, l, n)` called from `main` (or code `main` calls) inside a token: the call returns
with the invariant kept, the callee-saved registers kept, and `x0` public, its low word zero
exactly when the strings' first `n` bytes (terminators included) agree. -/
theorem treach_strncmp {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ T R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (T b).pc = strncmpAddr) (r : BitVec 64) (hr30 : ∀ b, (T b).regs.read 30 = r)
    (hrs : r ∈ returnSites strncmpAddr)
    (a l : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    (h0 : ∀ b, (T b).regs.read 0#5 = a) (h1 : ∀ b, (T b).regs.read 1#5 = l)
    (h2 : ∀ b, (T b).regs.read 2#5 = len64 n)
    (u v : Bytes) (hu : ∀ b, CStrAt (T b).mem a u) (hv : ∀ b, CStrAt (T b).mem l v)
    (hpu : ∀ x, InBuf (a, u.length + 1) x → ¬ (drvSec p false).mem x)
    (hpv : ∀ x, InBuf (l, v.length + 1) x → ¬ (drvSec p false).mem x)
    (h : ∀ U : Bool → State, CallInv p s₀ U R → (∀ b, (U b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, retInt (U b) = 0#32 ↔ (u ++ [0#8]).take n = (v ++ [0#8]).take n) →
      (U false).regs.read 0 = (U true).regs.read 0 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp : PlainArgs StrArgs := ⟨secArgs p, p.stackLo, ⟨a, l, n⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hinv.sp b]; simp only [drvStackNeed] at hlo; omega, by rw [hinv.sp b]; exact hsp48,
      fun x hx => ?_⟩
    rw [hinv.sp b] at hx
    obtain ⟨hrw, hni⟩ := hstk b x hx
    exact ⟨isRw_of_pv (hinv.pv b x).1 (hinv.pv b x).2 hrw, hni⟩
  have eargs : (strShape 3 pp).args = [a, l, len64 n] := by simp [strShape, pp]
  have hargs : ∀ b, ArgsAt (T b) (strShape 3 pp).args := fun b => by
    rw [eargs]
    refine ⟨fun i hi _ => ?_, fun j hj => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
    · simp only [List.length_cons, List.length_nil] at hj; omega
  have hpu' : BufPublic pp.sec (pp.arg.a, u.length + 1) := hpu
  have hpv' : BufPublic pp.sec (pp.arg.b, v.length + 1) := hpv
  have hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites strncmpAddr ∧
      (PlainPre pp.sec pp.stackLo (strShape 3 pp) (T b) ∧ (StrPre pp (T b) ∧ pp.arg.n < 2 ^ 64)) :=
    fun b => ⟨hinv.envok b, (hinv.good b).2.2, by rw [hinv.sp b]; exact hal,
      by rw [hr30 b]; exact hrs,
      ⟨hargs b, by simp [strShape], by simp [strShape], by simp [strShape],
        fun i hi hs => hs.2 (bitvec5_cases i (by simpa [strShape] using hi)),
        by simp [pp, secArgs, drvSec], by simp [strShape], by simp [strShape], by simp [strShape],
        by simp [strShape], by simp [strShape], hsk b⟩,
      ⟨⟨u, hu b, hpu'⟩, ⟨v, hv b, hpv'⟩⟩, hn⟩
  have hlow : LowEq pp.sec (T false) (T true) := by
    have := lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]
      · rw [h2, h2]) hinv.low
    exact this
  refine treach_call (Q := Q) hm.strncmp pp hpc (fun b => (hinv.good b).2.1) hinv.il
    (fun b hc => ?_) hpre hlow (fun b => by rw [hinv.sp b]; exact hst b) ?_
  · -- the entry is not the call's return
    rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, hr30 b] at hc
      subst hc
      revert hrs; decide
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hinv.good b).2.1] at hc <;> cases hc
  intro w U hcs hil hlowU hpost
  have hsub : (strSecOut 3 pp (T false)).Sub (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · exact h
      · simpa [drvSec] using h
    · rcases hx with h | h | h
      · exact h
      · obtain ⟨x', hx', -⟩ := h; simp [strShape] at hx'
      · right; unfold DrvScratch; rw [← hinv.sp false]; exact h
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact h (Or.inl rfl)
      · exact h rfl)
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil,
      fun b => ?_, fun b => envOk_of_kept (hinv.envok b) (hpost b).1, fun b => ?_,
      fun b x => ?_, fun b => ?_, fun b => ?_, lowEq_mono hsub hlowU⟩
    (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2)
    (fun b => (hpost b).2.2.2 u v (hu b) (hv b)) hx0
  · rw [(hpost b).2.1]; exact (hinv.good b).2.2
  · rw [(hpost b).2.2.1.1.2.2.1]; exact hinv.sp b
  · have := memFrame_trans (hinv.fr b) (hpost b).2.2.1.2.1
    refine memFrame_mono this fun x hx => ?_
    rcases hx with hx | hx | hx
    · exact hx
    · obtain ⟨x', hx', -⟩ := hx; simp [strShape] at hx'
    · left; unfold DrvScratch; rw [← hinv.sp b]; exact hx
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hinv.pv b x).1, v1.trans (hinv.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hinv.os b
  · rw [(hpost b).2.2.1.2.2.2.2.1]; exact hinv.tp b
  · rw [(hpost b).2.2.1.1.2.1, hr30 b]

end Q786

end
end

section
section
/-! # q786: a `strcmp` call from `main` (the analogue of `treach_strncmp`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem bitvec5_cases2 (i : BitVec 5) (h : i.toNat < 2) : i = 0#5 ∨ i = 1#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 := by omega
  rcases this with h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; exact BitVec.eq_of_toNat_eq h

/-- The driver's secrets with the two `strcmp` argument registers public. -/
def secArgs2 (p : DrvArgs) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ (i = 0#5 ∨ i = 1#5) }

theorem treach_strcmp {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ T R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (T b).pc = strcmpAddr) (r : BitVec 64) (hr30 : ∀ b, (T b).regs.read 30 = r)
    (hrs : r ∈ returnSites strcmpAddr)
    (a l : BitVec 64)
    (h0 : ∀ b, (T b).regs.read 0#5 = a) (h1 : ∀ b, (T b).regs.read 1#5 = l)
    (u v : Bytes) (hu : ∀ b, CStrAt (T b).mem a u) (hv : ∀ b, CStrAt (T b).mem l v)
    (hpu : ∀ x, InBuf (a, u.length + 1) x → ¬ (drvSec p false).mem x)
    (hpv : ∀ x, InBuf (l, v.length + 1) x → ¬ (drvSec p false).mem x)
    (h : ∀ U : Bool → State, CallInv p s₀ U R → (∀ b, (U b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, retInt (U b) = 0#32 ↔ u = v) →
      (U false).regs.read 0 = (U true).regs.read 0 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp : PlainArgs StrArgs := ⟨secArgs2 p, p.stackLo, ⟨a, l, 0⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hinv.sp b]; simp only [drvStackNeed] at hlo; omega, by rw [hinv.sp b]; exact hsp48,
      fun x hx => ?_⟩
    rw [hinv.sp b] at hx
    obtain ⟨hrw, hni⟩ := hstk b x hx
    exact ⟨isRw_of_pv (hinv.pv b x).1 (hinv.pv b x).2 hrw, hni⟩
  have eargs : (strShape 2 pp).args = [a, l] := by simp [strShape, pp]
  have hargs : ∀ b, ArgsAt (T b) (strShape 2 pp).args := fun b => by
    rw [eargs]
    refine ⟨fun i hi _ => ?_, fun j hj => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h0 b
      · exact h1 b
    · simp only [List.length_cons, List.length_nil] at hj; omega
  have hpu' : BufPublic pp.sec (pp.arg.a, u.length + 1) := hpu
  have hpv' : BufPublic pp.sec (pp.arg.b, v.length + 1) := hpv
  have hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites strcmpAddr ∧
      (PlainPre pp.sec pp.stackLo (strShape 2 pp) (T b) ∧ StrPre pp (T b)) :=
    fun b => ⟨hinv.envok b, (hinv.good b).2.2, by rw [hinv.sp b]; exact hal,
      by rw [hr30 b]; exact hrs,
      ⟨hargs b, by simp [strShape], by simp [strShape], by simp [strShape],
        fun i hi hs => hs.2 (bitvec5_cases2 i (by simpa [strShape] using hi)),
        by simp [pp, secArgs2, drvSec], by simp [strShape], by simp [strShape], by simp [strShape],
        by simp [strShape], by simp [strShape], hsk b⟩,
      ⟨⟨u, hu b, hpu'⟩, ⟨v, hv b, hpv'⟩⟩⟩
  have hlow : LowEq pp.sec (T false) (T true) := by
    have := lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5) (fun i hi => by
      rcases hi with rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]) hinv.low
    exact this
  refine treach_call (Q := Q) hm.strcmp pp hpc (fun b => (hinv.good b).2.1) hinv.il
    (fun b hc => ?_) hpre hlow (fun b => by rw [hinv.sp b]; exact hst b) ?_
  · -- the entry is not the call's return
    rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, hr30 b] at hc
      subst hc
      revert hrs; decide
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hinv.good b).2.1] at hc <;> cases hc
  intro w U hcs hil hlowU hpost
  have hsub : (strSecOut 2 pp (T false)).Sub (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · exact h
      · simpa [drvSec] using h
    · rcases hx with h | h | h
      · exact h
      · obtain ⟨x', hx', -⟩ := h; simp [strShape] at hx'
      · right; unfold DrvScratch; rw [← hinv.sp false]; exact h
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact h (Or.inl rfl)
      · exact h rfl)
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil,
      fun b => ?_, fun b => envOk_of_kept (hinv.envok b) (hpost b).1, fun b => ?_,
      fun b x => ?_, fun b => ?_, fun b => ?_, lowEq_mono hsub hlowU⟩
    (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2)
    (fun b => (hpost b).2.2.2 u v (hu b) (hv b)) hx0
  · rw [(hpost b).2.1]; exact (hinv.good b).2.2
  · rw [(hpost b).2.2.1.1.2.2.1]; exact hinv.sp b
  · have := memFrame_trans (hinv.fr b) (hpost b).2.2.1.2.1
    refine memFrame_mono this fun x hx => ?_
    rcases hx with hx | hx | hx
    · exact hx
    · obtain ⟨x', hx', -⟩ := hx; simp [strShape] at hx'
    · left; unfold DrvScratch; rw [← hinv.sp b]; exact hx
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hinv.pv b x).1, v1.trans (hinv.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hinv.os b
  · rw [(hpost b).2.2.1.2.2.2.2.1]; exact hinv.tp b
  · rw [(hpost b).2.2.1.1.2.1, hr30 b]

end Q786

end
end

section
section
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem drvGlobals_image {a : BitVec 64} (h : DrvGlobals a) : InImage a := by
  simp only [DrvGlobals, InRange, InImage, slotsAddr, BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

/-- Every byte of a range inside the image. -/
theorem img_range (x : BitVec 64) (n : Nat) (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000) :
    ∀ j, j < n → InImage (x + BitVec.ofNat 64 j) := by
  intro j hj
  unfold InImage InRange
  rw [toNat_add_ofNat x j (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem drvMem_of_frame {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p : DrvArgs} {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : s.os = s₀.os) (htp : s.tpidrEl0 = s₀.tpidrEl0) : DrvMem H E env p s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have nOth : ∀ a, ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => ha (dReg a h).1)
  have nImg : ∀ a, InImage a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    nOth a (fun h => env.others_offImage a h ha)
  have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2
  have nLive : ∀ e ∈ p.L, ∀ a, InRange e.1 e.2 a → s.mem.read8 a = s₀.mem.read8 a :=
    fun e he a ha => nOth a ((hlive e he).2 a ha).2.1
  have rd : ∀ a, IsReadable s₀.mem a → IsReadable s.mem a := fun a h =>
    isReadable_of_pv (hpv a).1 (hpv a).2 h
  have rw' : ∀ a, IsRw s₀.mem a → IsRw s.mem a := fun a h => isRw_of_pv (hpv a).1 (hpv a).2 h
  have imgLe : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → InImage (x + BitVec.ofNat 64 j)) →
      readLe s.mem x n = readLe s₀.mem x n := fun x n h =>
    readLe_congr fun j hj => nImg _ (h j hj)
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, ?_, ?_, dB, ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hos ▸ dIn, hos ▸ dOut, fun a ha => ⟨(dReg a ha).1, rw' a (dReg a ha).2⟩, dAo, dDis, ?_, dAl,
    dLo, dHi⟩
  · -- the allocator's representation
    refine hH.frame env p.L p.R p.b p.n p.t s₀ s dH ⟨fun a => hpv a, fun a _ ho _ => nOth a ho,
      by rw [hos], by rw [hos], by show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos], htp⟩
  · -- the error queue's
    refine hE.frame env p.O p.Q s₀ s dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact nImg a (errStatic_image ha)
    · exact nLive e (dB.2.2.1 e he) a ha
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    refine readLe_congr fun j hj => nLive _ hL _ (inRange_off _ _ _ (by simp [ctxBlock]; omega)
      (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rd a (dHk a ha).1, (nImg a (hooks_image ha)).trans (dHk a ha).2⟩
  · refine ⟨htp.trans dEnv.1, fun a ha => rw' a (dEnv.2.1 a ha), fun a ha => ?_⟩
    refine (nImg a ?_).trans (dEnv.2.2 a ha)
    simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
    omega
  · rw [← dSl]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals; exact (inRange_off slotsAddr 24 j (by omega) (by decide)))
  · rw [← dNs]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (8 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · rw [← dCap]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (16 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := by
      have := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
      exact this.1
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT _ (inRange_off _ _ _ (by simp only at hb ⊢; omega) (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rd a (a3 a ha)⟩
    · rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => imgLe x n (img_range x n h)
    refine ⟨fun a ha => rd a (x1 a ha), fun a ha => rw' a (x2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x3
    · rw [il _ _ (by decide)]; exact x4
    · rw [il _ _ (by decide)]; exact x5
    · rw [nImg _ (by simp only [InImage, InRange, libcAddr, BitVec.reduceAdd, BitVec.toNat_ofNat]; omega)]
      exact x6
    · rw [il _ _ (by decide)]; exact x7
    · rw [il _ _ (by decide)]; exact x8
    · rw [il _ _ (by decide)]; exact x9
    · rw [il _ _ (by decide)]; exact x10
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x11
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x12

end Q786

end
end

section
section
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_adrp (s : State) (d : BitVec 5) (off v : BitVec 64) (hd : (d == 31#5) = false)
    (h : (s.pc &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786

end
end

section
section
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-- A stop whose running states are at a loop head or at `main`'s epilogue (`TokStop`). -/
def TokLike (St : Bool → State → Prop) : Prop :=
  ∀ b u, St b u → u.status = .Running → u.pc = loopHead ∨ u.pc = mainEpilogue

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

/-- Changing registers and `pc` keeps `CallInv` when every register outside `x0`–`x18` ends equal
in the two runs. -/
theorem callInv_regs {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc' }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11,
      l12, l13, l14, l15⟩⟩

theorem readReg32_zero (s : State) :
    (s.readReg .W32 (.gpr 0#5) == 0#64) = true ↔ retInt s = 0#32 := by
  simp only [CpuState.readReg, CpuState.readReg32, retInt, beq_iff_eq, BitVec.truncate_eq_setWidth]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    exact this

/-- One `strncmp` probe of the dispatch chain, from its first instruction (offset `o` in the code
segment) to the branch target (match) or the next probe (no match). -/
theorem probe {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (htl : TokLike St)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0)
    (o : Nat) (lit : BitVec 12) (n16 : BitVec 16) (offbl offcb : BitVec 64)
    (hdec0 : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0))
    (hdec1 : decode (word (o + 4)) = some (.adr true (.gpr 1#5) 0xfffffffffffff000#64))
    (hdec2 : decode (word (o + 8)) = some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) lit false))
    (hdec3 : decode (word (o + 12)) = some (.moveWide .W32 .MOVZ (.gpr 2#5) n16 0))
    (hdec4 : decode (word (o + 16)) = some (.bl offbl))
    (hdec5 : decode (word (o + 20)) = some (.cbz .W32 false (.gpr 0#5) offcb))
    (ho : o + 24 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : ∀ j, j < 6 → BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ mainEpilogue)
    (hadrp : (BitVec.ofNat 64 (0x1001000 + o + 4) &&& 0xfffffffffffff000#64) +
      0xfffffffffffff000#64 = 0x1000000#64)
    (hbl : BitVec.ofNat 64 (0x1001000 + o + 4 * 4) + offbl = strncmpAddr)
    (hret : BitVec.ofNat 64 (0x1001000 + o + 4 * 5) ∈ returnSites strncmpAddr)
    {S : Bool → State} (hinv : CallInv p s₀ S R)
    (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (tok : BitVec 64) (h27 : ∀ b, (S b).regs.read 27#5 = tok)
    (u v : Bytes) (hu : ∀ b, CStrAt (S b).mem tok u)
    (hv : ∀ b, CStrAt (S b).mem (0x1000000#64 + lit.setWidth 64) v)
    (hpu : ∀ x, InBuf (tok, u.length + 1) x → ¬ (drvSec p false).mem x)
    (hpv : ∀ x, InBuf (0x1000000#64 + lit.setWidth 64, v.length + 1) x →
      ¬ (drvSec p false).mem x)
    (hyes : ∀ U : Bool → State, CallInv p s₀ U R →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + o + 4 * 5) + offcb) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (u ++ [0#8]).take n16.toNat = (v ++ [0#8]).take n16.toNat → TReach k St U Q)
    (hno : ∀ U : Bool → State, CallInv p s₀ U R →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + o + 4 * 6)) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (u ++ [0#8]).take n16.toNat ≠ (v ++ [0#8]).take n16.toNat → TReach k St U Q) :
    TReach k St S Q := by
  have hg := hinv.good
  have pcs : ∀ j, BitVec.ofNat 64 (0x1001000 + o + j) = BitVec.ofNat 64 (0x1001000 + (o + j)) :=
    fun j => by rw [Nat.add_assoc]
  have pcn : ∀ j, BitVec.ofNat 64 (0x1001000 + o + 4 * j) + 4#64 =
      BitVec.ofNat 64 (0x1001000 + o + 4 * (j + 1)) := fun j => by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 1
  have P0 : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o + 4 * 0) := fun b => by
    rw [hpc b, Nat.mul_zero, Nat.add_zero]
  have nst : ∀ (j : Nat) (U : Bool → State), j < 6 → (∀ b, (U b).status = .Running) →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + o + 4 * j)) → ∀ b, ¬ St b (U b) :=
    fun j U hj hr hp b => not_stop htl (hr b) (by rw [hp b]; exact (hnl j hj).1)
      (by rw [hp b]; exact (hnl j hj).2)
  have run : ∀ b, (S b).status = .Running := fun b => (hg b).2.1
  -- mov x0, x27
  refine tstepA _ o _ (fun _ s => { s with regs := s.regs.write 0#5 tok, pc := s.pc + 4#64 })
    hdec0 (by rw [Nat.mul_zero, Nat.add_zero]) (by omega) h4 (by simp) rfl (fun _ _ => rfl) hg P0
    (nst 0 S (by omega) run P0) (fun b => by rw [exec_movx _ _ _ rfl rfl, h27 b]) ?_
  have P1 : ∀ b, (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * 1) := fun b => by
    rw [P0 b, pcn 0]
  -- adrp x1, 0x1000000
  refine tstepA _ (o + 4) _ (fun _ s => { s with regs := s.regs.write 1#5 0x1000000#64, pc := s.pc + 4#64 })
    hdec1 (by rw [← pcs]) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (fun b => hg b) P1 (nst 1 _ (by omega) run P1)
    (fun b => exec_adrp _ _ _ _ rfl (by rw [P1 b]; exact hadrp)) ?_
  have P2 : ∀ b, (S b).pc + 4#64 + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * 2) := fun b => by
    rw [P1 b, pcn 1]
  -- add x1, x1, #lit
  refine tstepA _ (o + 8) _ (fun _ s => { s with regs := s.regs.write 1#5 (0x1000000#64 + lit.setWidth 64), pc := s.pc + 4#64 })
    hdec2 (by rw [← pcs]) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (fun b => hg b) P2 (nst 2 _ (by omega) run P2) (fun b => ?_) ?_
  · rw [exec_addi _ _ _ _ rfl rfl]
    simp only [rd_write, if_true, ↓reduceIte, BitVec.zeroExtend_eq_setWidth]
  have P3 : ∀ b, (S b).pc + 4#64 + 4#64 + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * 3) :=
    fun b => by rw [P2 b, pcn 2]
  -- mov w2, #n
  refine tstepA _ (o + 12) _ (fun _ s => { s with regs := s.regs.write 2#5 (n16.setWidth 64), pc := s.pc + 4#64 })
    hdec3 (by rw [← pcs]) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (fun b => hg b) P3 (nst 3 _ (by omega) run P3)
    (fun b => by rw [exec_movz32 _ _ _ rfl, BitVec.zeroExtend_eq_setWidth]) ?_
  have P4 : ∀ b, (S b).pc + 4#64 + 4#64 + 4#64 + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4 * 4) :=
    fun b => by rw [P3 b, pcn 3]
  -- bl strncmp
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o + 4 * 5)
  refine tstepA _ (o + 16) _ (fun _ s => { s with regs := s.regs.write 30#5 r, pc := strncmpAddr })
    hdec4 (by rw [← pcs]) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (fun b => hg b) P4 (nst 4 _ (by omega) run P4)
    (fun b => by
      have e1 : (S b).pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = r := by rw [P4 b, pcn 4]
      have e2 : (S b).pc + 4#64 + 4#64 + 4#64 + 4#64 + offbl = strncmpAddr := by rw [P4 b, hbl]
      rw [exec_bl]
      simp only [e1, e2]) ?_
  -- the call
  let Rf : Bool → RegFile := fun b =>
    (((((S b).regs.write 0#5 tok).write 1#5 0x1000000#64).write 1#5 (0x1000000#64 + lit.setWidth 64)).write
      2#5 (n16.setWidth 64)).write 30#5 r
  have hT := callInv_regs hinv Rf strncmpAddr (fun i hi => by
    have h30 : i = 30#5 ∨ i ≠ 30#5 := by by_cases h : i = 30#5 <;> simp [h]
    simp only [Rf, rd_write]
    have n0 : i ≠ 0#5 := fun e => hi (by rw [e]; decide)
    have n1 : i ≠ 1#5 := fun e => hi (by rw [e]; decide)
    have n2 : i ≠ 2#5 := fun e => hi (by rw [e]; decide)
    simp only [n0, n1, n2, if_false]
    split
    · rfl
    · exact hinv.low.1 i (by simpa [drvSec] using hi))
  refine TReach.congr (S' := fun b => { S b with regs := Rf b, pc := strncmpAddr }) (fun b => rfl) ?_
  refine treach_strncmp hm (mainStop_of_tokLike htl p.sp) hT hstk hlo hsp48 hal (fun _ => rfl) r
    (fun b => by simp [Rf, rd_write]) hret tok (0x1000000#64 + lit.setWidth 64) n16.toNat
    (by have := n16.isLt; omega)
    (fun b => by simp [Rf, rd_write]) (fun b => by simp [Rf, rd_write])
    (fun b => by simp [Rf, rd_write, len64, BitVec.ofNat_toNat]) u v hu hv hpu hpv ?_
  intro U hU hUpc hUcs hret0 hx0
  have hrd : ∀ b, (U b).readReg .W32 (.gpr 0#5) = (U false).readReg .W32 (.gpr 0#5) := by
    intro b; cases b
    · rfl
    · simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64]
      exact congrArg (fun x => BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (0#5 == 31#5) = true then 0#64 else x))) hx0.symm
  let c : Bool := ((U false).readReg .W32 (.gpr 0#5) == 0#64)
  have cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i := by
    intro b i h1 h2
    rw [hUcs b i h1 h2]
    have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
    have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [Rf, rd_write, n0, n1, n2, n30, if_false]
  have Ur : ∀ b, (U b).status = .Running := fun b => (hU.good b).2.1
  refine tstepA _ (o + 20) _ (fun _ s => { s with pc := if c = true then r + offcb else r + 4#64 })
    hdec5 (by rw [← pcs]) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (fun b => hU.good b) hUpc (nst 5 _ (by omega) Ur hUpc) (fun b => by
      rw [exec_cbz32, hrd b, hUpc b]) ?_
  have keep : ∀ pc' : BitVec 64, CallInv p s₀ (fun b => { U b with pc := pc' }) R := fun pc' =>
    callInv_regs hU (fun b => (U b).regs) pc' (fun i hi => hU.low.1 i (by simpa [drvSec] using hi))
  by_cases hc : c = true
  · simp only [hc, if_true]
    refine hyes _ (keep _) (fun _ => rfl) cs ?_
    exact ((hret0 false).mp ((readReg32_zero (U false)).mp hc))
  · simp only [hc, if_false, Bool.false_eq_true]
    refine hno _ (keep _) (fun _ => by rw [← pcn 5]) cs ?_
    intro he
    exact hc ((readReg32_zero (U false)).mpr ((hret0 false).mpr he))

end Q786

end
end

section
section
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- Read-only data as `m` holds it. -/
def RoData (m : Memory) : Prop :=
  ∀ i, i < 0x1000 → (∃ q, m.perm (0x1000000#64 + BitVec.ofNat 64 i) = some q ∧ q.r = true) ∧
    m.metaReadable (0x1000000#64 + BitVec.ofNat 64 i) = true ∧
    m.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i

set_option maxRecDepth 20000 in
theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem add_ofNat_add (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A C string in read-only data. -/
theorem cstrAt_ro {m : Memory} (hl : RoData m) (o : Nat) (v : Bytes)
    (ho : o + v.length + 1 ≤ 0x1000)
    (hv : (List.range (v.length + 1)).map (fun j => scriptElfAt (o + j)) = v ++ [0#8])
    (hnz : ∀ b ∈ v, b ≠ 0#8) :
    CStrAt m (0x1000000#64 + BitVec.ofNat 64 o) v := by
  refine ⟨?_, hnz, ?_, ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [← hv]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    rw [add_ofNat_add]; exact (hl (o + j) (by omega)).2.2
  · intro j hj
    rw [add_ofNat_add]
    exact ⟨(hl (o + j) (by omega)).1, (hl (o + j) (by omega)).2.1⟩

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

/-- Secret memory of the driver lies off the image and off the command line. -/
theorem drvSec_mem_off {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hH : HeapOk_v2 prog H) (hd : DrvMem H E env p s) {a : BitVec 64}
    (ha : (drvSec p false).mem a) : ¬ InImage a ∧ ¬ ArgvMem p a := by
  obtain ⟨-, -, hHi, -, hbl, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, hargo, hdisj, -⟩ := hd
  rcases ha with ⟨x, hx, hq, hin⟩ | hs
  · have hL := (hbl.2.2.2.2.1 x hx).1
    obtain ⟨-, hlv⟩ := hH.live _ _ _ _ _ _ _ hHi
    obtain ⟨hb48, hall⟩ := hlv _ hL
    have hblk : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
      unfold ctxBlock InRange at *
      simp only at hb48 ⊢
      have h8 : 8 ≤ x.q.toNat := by
        rcases Nat.lt_or_ge x.q.toNat 8 with hlt | h8
        · have : (x.q - 8#64).toNat = x.q.toNat + 2 ^ 64 - 8 := by
            rw [BitVec.toNat_sub]; simp; omega
          omega
        · exact h8
      have : (x.q - 8#64).toNat = x.q.toNat - 8 := by
        rw [BitVec.toNat_sub]; simp; omega
      omega
    obtain ⟨-, ho, hi⟩ := hall a hblk
    exact ⟨hi, fun hm => ho (hargo a hm)⟩
  · exact ⟨env.others_offImage a (hreg a (Or.inr hs)).1, hdisj a (Or.inr hs)⟩

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786

end
end

section
section
/-! # q786: `cbz w0` / `cbnz w0` on a call's public result -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

/-- A `cbz w0` (`nz = false`) or `cbnz w0` (`nz = true`) at offset `o` after a call whose result
`x0` is public: both runs jump, or both fall through. -/
theorem cbr {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St)
    (o : Nat) (nz : Bool) (off : BitVec 64)
    (hdec : decode (word o) = some (.cbz .W32 nz (.gpr 0#5) off)) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : CallInv p s₀ U R) (hpc : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx0 : (U false).regs.read 0 = (U true).regs.read 0)
    (hjump : CallInv p s₀ (fun b => { U b with pc := BitVec.ofNat 64 (0x1001000 + o) + off }) R →
      (retInt (U false) = 0#32 ↔ nz = false) →
      TReach k St (fun b => { U b with pc := BitVec.ofNat 64 (0x1001000 + o) + off }) Q)
    (hfall : CallInv p s₀ (fun b => { U b with pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) R →
      (retInt (U false) = 0#32 ↔ nz = true) →
      TReach k St (fun b => { U b with pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St U Q := by
  have hrd : ∀ b, (U b).readReg .W32 (.gpr 0#5) = (U false).readReg .W32 (.gpr 0#5) := by
    intro b; cases b
    · rfl
    · simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64]
      exact congrArg (fun x => BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (0#5 == 31#5) = true then 0#64 else x))) hx0.symm
  let pc0 := BitVec.ofNat 64 (0x1001000 + o)
  let c : Bool := ((U false).readReg .W32 (.gpr 0#5) == 0#64)
  have Ur : ∀ b, (U b).status = .Running := fun b => (hU.good b).2.1
  have keep : ∀ pc' : BitVec 64, CallInv p s₀ (fun b => { U b with pc := pc' }) R := fun pc' =>
    callInv_regs hU (fun b => (U b).regs) pc' (fun i hi => hU.low.1 i (by simpa [drvSec] using hi))
  have hz := readReg32_zero (U false)
  refine tstepA _ o _ (fun _ s => { s with pc := if c = !nz then pc0 + off else pc0 + 4#64 })
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl)
    (fun b => hU.good b) hpc
    (fun b => not_stop htl (Ur b) (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) ?_
  · cases nz
    · rw [exec_cbz32, hrd b, hpc b]
      by_cases hc : ((U false).readReg .W32 (.gpr 0#5) == 0#64) = true <;> simp [c, hc, pc0]
    · rw [exec_cbnz32, hrd b, hpc b]
      by_cases hc : ((U false).readReg .W32 (.gpr 0#5) == 0#64) = true <;> simp [c, hc, pc0]
  · by_cases hj : c = !nz
    · simp only [hj, if_true]
      refine hjump (keep _) ?_
      cases nz <;> simp at hj <;> simp [c] at hj <;> simp [← hz, hj]
    · simp only [hj, if_false]
      refine hfall (keep _) ?_
      cases nz <;> simp at hj <;> simp [c] at hj <;> simp [← hz, hj]

end Q786

end
end

section
section
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem callInv_bl {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (r tgt : BitVec 64) :
    CallInv p s₀ (fun b => { S b with regs := (S b).regs.write 30#5 r, pc := tgt }) R :=
  callInv_regs hinv (fun b => (S b).regs.write 30#5 r) tgt (fun i hi => by
    simp only [rd_write]
    split
    · rfl
    · exact hinv.low.1 i (by simpa [drvSec] using hi))

/-- The state after `bl`: return address `r` in `x30`, `pc` at the callee. -/
def blS (r tgt : BitVec 64) (s : State) : State := { s with regs := s.regs.write 30#5 r, pc := tgt }

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

theorem cs_write30 {S : State} {r : BitVec 64} (i : BitVec 5) (h2 : i.toNat ≤ 29) :
    (S.regs.write 30#5 r).read i = S.regs.read i := by
  have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
  simp only [rd_write, n30, if_false]

/-- `bl strncmp` at offset `o` with the arguments in `x0`–`x2`, to the return site. -/
theorem bl_strncmp {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (htl : TokLike St)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0)
    (o : Nat) (offbl : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = strncmpAddr)
    (hret : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites strncmpAddr)
    {S : Bool → State} (hinv : CallInv p s₀ S R)
    (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (a l : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    (h0 : ∀ b, (S b).regs.read 0#5 = a) (h1 : ∀ b, (S b).regs.read 1#5 = l)
    (h2 : ∀ b, (S b).regs.read 2#5 = len64 n)
    (u v : Bytes) (hu : ∀ b, CStrAt (S b).mem a u) (hv : ∀ b, CStrAt (S b).mem l v)
    (hpu : ∀ x, InBuf (a, u.length + 1) x → ¬ (drvSec p false).mem x)
    (hpv : ∀ x, InBuf (l, v.length + 1) x → ¬ (drvSec p false).mem x)
    (h : ∀ U : Bool → State, CallInv p s₀ U R →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + (o + 4))) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (retInt (U false) = 0#32 ↔ (u ++ [0#8]).take n = (v ++ [0#8]).take n) →
      (U false).regs.read 0 = (U true).regs.read 0 →
      TReach k St U Q) :
    TReach k St S Q := by
  refine bl_step htl o offbl strncmpAddr hdec ho h4 hnl hbl hinv.good hpc ?_
  have hT := callInv_bl hinv (BitVec.ofNat 64 (0x1001000 + o + 4)) strncmpAddr
  have w : ∀ b (i : BitVec 5), i.toNat ≤ 29 →
      ((S b).regs.write 30#5 (BitVec.ofNat 64 (0x1001000 + o + 4))).read i = (S b).regs.read i :=
    fun b i hi => cs_write30 i hi
  refine treach_strncmp hm (mainStop_of_tokLike htl p.sp) hT hstk hlo hsp48 hal (fun _ => rfl) _
    (fun b => by simp [blS, rd_write]) hret a l n hn
    (fun b => by unfold blS; rw [w b _ (by decide)]; exact h0 b) (fun b => by unfold blS; rw [w b _ (by decide)]; exact h1 b)
    (fun b => by unfold blS; rw [w b _ (by decide)]; exact h2 b) u v hu hv hpu hpv ?_
  intro U hU hUpc hUcs hret0 hx0
  refine h U hU (fun b => by rw [hUpc b, Nat.add_assoc]) (fun b i h1 h2 => ?_) (hret0 false) hx0
  rw [hUcs b i h1 h2]; exact w b i h2

/-- `bl strcmp` at offset `o` with the arguments in `x0`, `x1`, to the return site. -/
theorem bl_strcmp {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (htl : TokLike St)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0)
    (o : Nat) (offbl : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = strcmpAddr)
    (hret : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites strcmpAddr)
    {S : Bool → State} (hinv : CallInv p s₀ S R)
    (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (a l : BitVec 64)
    (h0 : ∀ b, (S b).regs.read 0#5 = a) (h1 : ∀ b, (S b).regs.read 1#5 = l)
    (u v : Bytes) (hu : ∀ b, CStrAt (S b).mem a u) (hv : ∀ b, CStrAt (S b).mem l v)
    (hpu : ∀ x, InBuf (a, u.length + 1) x → ¬ (drvSec p false).mem x)
    (hpv : ∀ x, InBuf (l, v.length + 1) x → ¬ (drvSec p false).mem x)
    (h : ∀ U : Bool → State, CallInv p s₀ U R →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + (o + 4))) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (S b).regs.read i) →
      (retInt (U false) = 0#32 ↔ u = v) →
      (U false).regs.read 0 = (U true).regs.read 0 →
      TReach k St U Q) :
    TReach k St S Q := by
  refine bl_step htl o offbl strcmpAddr hdec ho h4 hnl hbl hinv.good hpc ?_
  have hT := callInv_bl hinv (BitVec.ofNat 64 (0x1001000 + o + 4)) strcmpAddr
  have w : ∀ b (i : BitVec 5), i.toNat ≤ 29 →
      ((S b).regs.write 30#5 (BitVec.ofNat 64 (0x1001000 + o + 4))).read i = (S b).regs.read i :=
    fun b i hi => cs_write30 i hi
  refine treach_strcmp hm (mainStop_of_tokLike htl p.sp) hT hstk hlo hsp48 hal (fun _ => rfl) _
    (fun b => by simp [blS, rd_write]) hret a l
    (fun b => by unfold blS; rw [w b _ (by decide)]; exact h0 b) (fun b => by unfold blS; rw [w b _ (by decide)]; exact h1 b)
    u v hu hv hpu hpv ?_
  intro U hU hUpc hUcs hret0 hx0
  refine h U hU (fun b => by rw [hUpc b, Nat.add_assoc]) (fun b i h1 h2 => ?_) (hret0 false) hx0
  rw [hUcs b i h1 h2]; exact w b i h2

end Q786

end
end

section
section
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

theorem memFrame_refl (fp : BitVec 64 → Prop) (s : State) : MemFrame fp s s :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- `CallInv` at the token's entry. -/
theorem callInv_entry {s : Bool → State} (h : TokEntry H E C env p s) (R : BitVec 64 → Prop) :
    CallInv p s s R := by
  refine ⟨fun b => ⟨code_of_loaded (h.2.2.1 b), h.2.1 b, (tokEntry_drvAt h b).2.1⟩, h.2.2.1,
    fun b => (tokEntry_drvMem h b).2.1, fun b => ?_, fun b => memFrame_refl _ _,
    fun b a => ⟨rfl, rfl⟩, fun b => rfl, fun b => rfl, h.2.2.2.2.2⟩
  obtain ⟨-, -, -, -, -, -, -, henv, -⟩ := tokEntry_drvMem h b
  exact henv

/-- A frame `R` the dispatch may write besides the scratch stack: off the command line. -/
def ROk (p : DrvArgs) (R : BitVec 64 → Prop) : Prop :=
  ∀ a, R a → ¬ ArgvMem p a ∧ ¬ InImage a

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

/-- The token's bytes are public. -/
theorem tok_pub {prog : Program} {s : Bool → State} (hH : HeapOk_v2 prog H) (h : TokEntry H E C env p s) :
    ∀ x, InBuf (tokAddr p, (tokStr p).length + 1) x → ¬ (drvSec p false).mem x := by
  intro x hx hs
  have hd := tokEntry_drvMem h false
  have hi := tokEntry_drvAt h false
  obtain ⟨-, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  exact (drvSec_mem_off hH hd hs).2 (hm x hx)

/-- A literal string in read-only data, at any point of the dispatch. -/
theorem lit_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    {U : Bool → State} (hU : CallInv p s U R) (b : Bool) (o : Nat) (v : Bytes)
    (ho : o + v.length + 1 ≤ 0x1000)
    (hv : (List.range (v.length + 1)).map (fun j => scriptElfAt (o + j)) = v ++ [0#8])
    (hnz : ∀ c ∈ v, c ≠ 0#8) :
    CStrAt (U b).mem (0x1000000#64 + BitVec.ofNat 64 o) v :=
  cstrAt_ro (roData_of_loaded (hU.il b)) o v ho hv hnz

/-- The literal's bytes are public. -/
theorem lit_pub {prog : Program} {s : Bool → State} (hH : HeapOk_v2 prog H) (h : TokEntry H E C env p s)
    (o n : Nat) (ho : o + n ≤ 0x1000) :
    ∀ x, InBuf (0x1000000#64 + BitVec.ofNat 64 o, n) x → ¬ (drvSec p false).mem x := by
  intro x hx hs
  have hd := tokEntry_drvMem h false
  apply (drvSec_mem_off hH hd hs).1
  unfold InBuf InRange at hx
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
  unfold InImage InRange
  simp only [BitVec.toNat_ofNat]
  omega

end Q786

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem setWidth_12 (lit : BitVec 12) : lit.setWidth 64 = BitVec.ofNat 64 lit.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-- `DAt` after callee-saved registers were kept. -/
theorem dAt_of {s U V : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    (hU : DAt p s R pc U) (hV : CallInv p s V R) (hpc : ∀ b, (V b).pc = pc')
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (U b).regs.read i) :
    DAt p s R pc' V :=
  ⟨hV, hpc, fun b i h1 h2 h27 => (hcs b i h1 h2).trans (hU.cs b i h1 h2 h27),
    fun b => (hcs b 27#5 (by decide) (by decide)).trans (hU.x27 b)⟩

/-- One standard `strncmp` probe in terms of `DAt`. -/
theorem probeD {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (hR : ROk p R) (htl : TokLike St)
    (o : Nat) (lit : BitVec 12) (n16 : BitVec 16) (offbl offcb : BitVec 64) (v : Bytes)
    (hdec0 : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0))
    (hdec1 : decode (word (o + 4)) = some (.adr true (.gpr 1#5) 0xfffffffffffff000#64))
    (hdec2 : decode (word (o + 8)) = some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) lit false))
    (hdec3 : decode (word (o + 12)) = some (.moveWide .W32 .MOVZ (.gpr 2#5) n16 0))
    (hdec4 : decode (word (o + 16)) = some (.bl offbl))
    (hdec5 : decode (word (o + 20)) = some (.cbz .W32 false (.gpr 0#5) offcb))
    (ho : o + 24 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : ∀ j, j < 6 → BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ mainEpilogue)
    (hadrp : (BitVec.ofNat 64 (0x1001000 + o + 4) &&& 0xfffffffffffff000#64) +
      0xfffffffffffff000#64 = 0x1000000#64)
    (hbl : BitVec.ofNat 64 (0x1001000 + o + 4 * 4) + offbl = strncmpAddr)
    (hret : BitVec.ofNat 64 (0x1001000 + o + 4 * 5) ∈ returnSites strncmpAddr)
    (hvl : lit.toNat + v.length + 1 ≤ 0x1000)
    (hv : (List.range (v.length + 1)).map (fun j => scriptElfAt (lit.toNat + j)) = v ++ [0#8])
    (hnz : ∀ c ∈ v, c ≠ 0#8)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (hyes : ∀ V : Bool → State, DAt p s R (BitVec.ofNat 64 (0x1001000 + o + 4 * 5) + offcb) V →
      (tokStr p ++ [0#8]).take n16.toNat = (v ++ [0#8]).take n16.toNat → TReach k St V Q)
    (hno : ∀ V : Bool → State, DAt p s R (BitVec.ofNat 64 (0x1001000 + o + 4 * 6)) V →
      (tokStr p ++ [0#8]).take n16.toNat ≠ (v ++ [0#8]).take n16.toNat → TReach k St V Q) :
    TReach k St U Q := by
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hla : (0x1000000#64 + lit.setWidth 64) = 0x1000000#64 + BitVec.ofNat 64 lit.toNat := by
    rw [setWidth_12]
  refine probe hm htl hstk' hlo hsp48 hal o lit n16 offbl offcb hdec0 hdec1 hdec2 hdec3 hdec4 hdec5
    ho h4 hnl hadrp hbl hret hU.inv hU.pc (tokAddr p) hU.x27 (tokStr p) v
    (tok_at he hR hU.inv) (fun b => by rw [hla]; exact lit_at he hU.inv b _ v hvl hv hnz)
    (tok_pub hH he) (by rw [hla]; exact lit_pub hH he _ _ (by omega))
    (fun V hV hpc hcs hm' => hyes V (dAt_of hU hV hpc hcs) hm')
    (fun V hV hpc hcs hm' => hno V (dAt_of hU hV hpc hcs) hm')

end Q786

end
end

section
section
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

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

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem shl3 (i : Nat) : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ 3 = 8 from rfl, Nat.mul_comm 8 i, Nat.mod_mul_mod]

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- From the loop head through the first probe. -/
theorem head {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (hR : ROk p R) (htl : TokLike St) (hns0 : ∀ b, ¬ St b (s b))
    (hnew : ∀ V : Bool → State, DAt p s R 0x100190c#64 V →
      (tokStr p ++ [0#8]).take 4 = (litNew ++ [0#8]).take 4 → TReach k St V Q)
    (hrest : ∀ V : Bool → State, DAt p s R 0x1001770#64 V →
      (tokStr p ++ [0#8]).take 4 ≠ (litNew ++ [0#8]).take 4 → TReach k St V Q) :
    TReach k St s Q := by
  have h0 := callInv_entry he R
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hda := tokEntry_drvAt he
  have hi1 := (hda false).2.2.2.2.2.2.2.2.2.2.1
  have hi2 := (hda false).2.2.2.2.2.2.2.2.2.2.2
  have run : ∀ b, (s b).status = .Running := he.2.1
  have nst : ∀ (U : Bool → State) (c : BitVec 64), (∀ b, (U b).status = .Running) →
      (∀ b, (U b).pc = c) → c ≠ loopHead → c ≠ mainEpilogue → ∀ b, ¬ St b (U b) :=
    fun U c hr hp h1 h2 b => not_stop htl (hr b) (by rw [hp b]; exact h1) (by rw [hp b]; exact h2)
  -- ldr x27, [x25, x24, lsl #3]
  let ea := p.argv + BitVec.ofNat 64 (8 * p.i)
  refine tstepLdr loopHead 0x758 .W64 .X64 27#5
    (.RegOffset (.gpr 25#5) (.gpr 24#5) .UXTX 3) ea (fun _ => tokAddr p)
    rfl rfl (by decide) (by decide) rfl h0.good he.1 hns0 (fun _ => rfl) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) ?_
  · have h24 := (hda b).2.2.2.2.2.1
    have h25 := (hda b).2.2.2.2.2.2.1
    simp only [evalAddrMode, extendVal, CpuState.readReg64]
    simp only [show ((25#5 : BitVec 5) == 31#5) = false from rfl,
      show ((24#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    rw [show (25#5 : BitVec 5) = 25 from rfl, show (24#5 : BitVec 5) = 24 from rfl, h24, h25,
      shl3]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, hb48, -⟩ := (hda b).1
    apply canRead_of
    intro j hj
    have hj8 : j < 8 := hj
    apply hav.2.2
    left
    unfold InRange
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  · have ht := (tok_cstrAt (hda b).1 hi1 hi2).2.1
    show (s b).mem.read64 ea = tokAddr p
    apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ht]
  -- the first probe: mov x1, x26; mov w2, #4; mov x0, x27; bl strncmp; cbz w0
  let R1 : Bool → RegFile := fun b => (s b).regs.write 27#5 (tokAddr p)
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read 26#5)
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((4#16 : BitVec 16).zeroExtend 64)
  let R4 : Bool → RegFile := fun b => (R3 b).write 0#5 ((R3 b).read 27#5)
  have I1 : CallInv p s (fun b => { s b with regs := R1 b, pc := loopHead + 4#64 }) R :=
    callInv_regs h0 R1 _ (fun i hi => by
      simp only [R1, rd_write]; split
      · rfl
      · exact h0.low.1 i (by simpa [drvSec] using hi))
  refine tstepA _ 0x75c (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 26#5) .LSL 0) (fun b _ => { s b with regs := R2 b, pc := loopHead + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) I1.good (fun _ => rfl)
    (nst _ _ (fun b => run b) (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_movx _ _ _ rfl rfl]) ?_
  refine tstepA _ 0x760 (.moveWide .W32 .MOVZ (.gpr 2#5) 4#16 0) (fun b _ => { s b with regs := R3 b, pc := loopHead + 4#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (fun b => ⟨(I1.good b).1, run b, (I1.good b).2.2⟩) (fun _ => rfl)
    (nst _ _ (fun b => run b) (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_movz32 _ _ _ rfl]) ?_
  refine tstepA _ 0x764 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0)
    (fun b _ => { s b with regs := R4 b, pc := loopHead + 4#64 + 4#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (fun b => ⟨(I1.good b).1, run b, (I1.good b).2.2⟩) (fun _ => rfl)
    (nst _ _ (fun b => run b) (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_movx _ _ _ rfl rfl]) ?_
  have I4 : CallInv p s (fun b => { s b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + 0x768) }) R :=
    callInv_regs h0 R4 _ (fun i hi => by
      have n0 : i ≠ 0#5 := fun e => hi (by rw [e]; decide)
      have n1 : i ≠ 1#5 := fun e => hi (by rw [e]; decide)
      have n2 : i ≠ 2#5 := fun e => hi (by rw [e]; decide)
      simp only [R4, R3, R2, R1, rd_write, n0, n1, n2, if_false]
      split
      · rfl
      · exact h0.low.1 i (by simpa [drvSec] using hi))
  refine TReach.congr (S' := fun b => { s b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + 0x768) })
    (fun b => by rw [show loopHead + 4#64 + 4#64 + 4#64 + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x768) by decide]) ?_
  have h26 : ∀ b, (s b).regs.read 26#5 = newStrAddr := fun b => (hda b).2.2.2.2.2.2.2.1
  have hnsa : newStrAddr = 0x1000000#64 + BitVec.ofNat 64 0x30c := by decide
  refine bl_strncmp hm htl hstk' hlo hsp48 hal 0x768 0xc2ec rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) I4 (fun _ => rfl) (tokAddr p) newStrAddr 4
    (by decide) (fun b => by simp [R4, R3, R2, R1, rd_write])
    (fun b => by simp [R4, R3, R2, R1, rd_write, h26])
    (fun b => by simp [R4, R3, R2, R1, rd_write, len64]) (tokStr p) litNew
    (tok_at he hR I4) (fun b => by
      rw [hnsa]; exact lit_at he I4 b 0x30c litNew (by decide) (by decide +kernel) (by decide))
    (tok_pub hH he) (by rw [hnsa]; exact lit_pub hH he _ _ (by decide)) ?_
  intro U hU hUpc hUcs hret0 hx0
  have hdU : DAt p s R (BitVec.ofNat 64 (0x1001000 + 0x76c)) U := by
    refine ⟨hU, hUpc, fun b i h1 h2 h27 => ?_, fun b => ?_⟩
    · rw [hUcs b i h1 h2]
      have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
      have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
      have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
      simp only [R4, R3, R2, R1, rd_write, n0, n1, n2, h27, if_false]
    · rw [hUcs b 27#5 (by decide) (by decide)]
      simp [R4, R3, R2, R1, rd_write]
  refine cbr htl 0x76c false 0x1a0 rfl (by decide) (by decide) (by decide) hU hUpc hx0
    (fun hV hz => hnew _ (dAt_of hdU hV
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x76c) + 0x1a0#64 = 0x100190c#64 by decide)
      (fun _ _ _ _ => rfl)) (hret0.mp (hz.mpr rfl)))
    (fun hV hz => hrest _ (dAt_of hdU hV
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x76c) + 4#64 = 0x1001770#64 by decide)
      (fun _ _ _ _ => rfl)) (fun he' => absurd (hz.mp (hret0.mpr he')) (by simp)))

end Q786

end
end

section
section
/-!
# q786: the dispatch's standard probes, `0x1001770` to `0x10018a7`

Thirteen `strncmp` probes in a row (`init:` … `getiv:`), each a `probeD`. Every match goes to
its command's code (a hypothesis here); no match goes on to the `taglen:` probe at `0x10018a8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem dAt_pc {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop} {pc pc' : BitVec 64}
    {U : Bool → State} (h : DAt p s R pc U) (e : pc = pc') : DAt p s R pc' U := e ▸ h

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The thirteen standard probes. -/
theorem probes13 {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State} {R : BitVec 64 → Prop}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (hR : ROk p R) (htl : TokLike St)
    (h0 : ∀ V : Bool → State, DAt p s R 0x100190c#64 V →
      (tokStr p ++ [0#8]).take 5 = (litInit ++ [0#8]).take 5 → TReach k St V Q)
    (h1 : ∀ V : Bool → State, DAt p s R 0x100190c#64 V →
      (tokStr p ++ [0#8]).take 6 = (litInitd ++ [0#8]).take 6 → TReach k St V Q)
    (h2 : ∀ V : Bool → State, DAt p s R 0x1001a88#64 V →
      (tokStr p ++ [0#8]).take 5 = (litSeal ++ [0#8]).take 5 → TReach k St V Q)
    (h3 : ∀ V : Bool → State, DAt p s R 0x1001ba0#64 V →
      (tokStr p ++ [0#8]).take 5 = (litOpen ++ [0#8]).take 5 → TReach k St V Q)
    (h4 : ∀ V : Bool → State, DAt p s R 0x1001c3c#64 V →
      (tokStr p ++ [0#8]).take 8 = (litScatter ++ [0#8]).take 8 → TReach k St V Q)
    (h5 : ∀ V : Bool → State, DAt p s R 0x1001ef4#64 V →
      (tokStr p ++ [0#8]).take 7 = (litGather ++ [0#8]).take 7 → TReach k St V Q)
    (h6 : ∀ V : Bool → State, DAt p s R 0x1002130#64 V →
      (tokStr p ++ [0#8]).take 6 = (litSealv ++ [0#8]).take 6 → TReach k St V Q)
    (h7 : ∀ V : Bool → State, DAt p s R 0x1002140#64 V →
      (tokStr p ++ [0#8]).take 6 = (litOpenv ++ [0#8]).take 6 → TReach k St V Q)
    (h8 : ∀ V : Bool → State, DAt p s R 0x1002254#64 V →
      (tokStr p ++ [0#8]).take 7 = (litOpenvd ++ [0#8]).take 7 → TReach k St V Q)
    (h9 : ∀ V : Bool → State, DAt p s R 0x1002150#64 V →
      (tokStr p ++ [0#8]).take 5 = (litZero ++ [0#8]).take 5 → TReach k St V Q)
    (h10 : ∀ V : Bool → State, DAt p s R 0x1002150#64 V →
      (tokStr p ++ [0#8]).take 5 = (litFree ++ [0#8]).take 5 → TReach k St V Q)
    (h11 : ∀ V : Bool → State, DAt p s R 0x1002150#64 V →
      (tokStr p ++ [0#8]).take 5 = (litAead ++ [0#8]).take 5 → TReach k St V Q)
    (h12 : ∀ V : Bool → State, DAt p s R 0x1002150#64 V →
      (tokStr p ++ [0#8]).take 6 = (litGetiv ++ [0#8]).take 6 → TReach k St V Q)
    (hnext : ∀ V : Bool → State, DAt p s R 0x10018a8#64 V → TReach k St V Q)
    {U : Bool → State} (hU : DAt p s R 0x1001770#64 U) : TReach k St U Q := by
  -- init:
  refine probeD hm hH he hR htl 0x770 0x23f#12 5#16 0xc2d4#64 0x188#64 litInit
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hU (by decide))
    (fun V hV hmt => h0 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- initd:
  refine probeD hm hH he hR htl 0x788 0x20d#12 6#16 0xc2bc#64 0x170#64 litInitd
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h1 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- seal:
  refine probeD hm hH he hR htl 0x7a0 0x225#12 5#16 0xc2a4#64 0x2d4#64 litSeal
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h2 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- open:
  refine probeD hm hH he hR htl 0x7b8 0x233#12 5#16 0xc28c#64 0x3d4#64 litOpen
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h3 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- scatter:
  refine probeD hm hH he hR htl 0x7d0 0x21c#12 8#16 0xc274#64 0x458#64 litScatter
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h4 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- gather:
  refine probeD hm hH he hR htl 0x7e8 0x22b#12 7#16 0xc25c#64 0x6f8#64 litGather
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h5 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- sealv:
  refine probeD hm hH he hR htl 0x800 0x2b5#12 6#16 0xc244#64 0x91c#64 litSealv
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h6 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- openv:
  refine probeD hm hH he hR htl 0x818 0x200#12 6#16 0xc22c#64 0x914#64 litOpenv
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h7 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- openvd:
  refine probeD hm hH he hR htl 0x830 0x311#12 7#16 0xc214#64 0xa10#64 litOpenvd
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h8 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- zero:
  refine probeD hm hH he hR htl 0x848 0x2af#12 5#16 0xc1fc#64 0x8f4#64 litZero
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h9 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- free:
  refine probeD hm hH he hR htl 0x860 0x207#12 5#16 0xc1e4#64 0x8dc#64 litFree
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h10 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- aead:
  refine probeD hm hH he hR htl 0x878 0x239#12 5#16 0xc1cc#64 0x8c4#64 litAead
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h11 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  -- getiv:
  refine probeD hm hH he hR htl 0x890 0x319#12 6#16 0xc1b4#64 0x8ac#64 litGetiv
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hV (by decide))
    (fun V hV hmt => h12 V (dAt_pc hV (by decide)) hmt) (fun V hV _ => ?_)
  exact hnext V (dAt_pc hV (by decide))

end Q786

end
end

section
section
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- An 8-byte store of the same value at the same address in both runs, every byte in `R`,
writable and off the image, keeps `CallInv`. -/
theorem callInv_store {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea v pc' : BitVec 64) (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea v, pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) v (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 v (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => read8_write64_congr _ _ _ (l7 a ha), l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q786

end
end

section
section
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- One register write and `pc` change. -/
def wrS (d : BitVec 5) (v pc : BitVec 64) (s : State) : State := { s with regs := s.regs.write d v, pc := pc }

/-- A `pc` change. -/
def pcS (pc : BitVec 64) (s : State) : State := { s with pc := pc }

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem dstep (htl : TokLike St) (o : Nat) (i : Instr) (d : BitVec 5) (hd : d.toNat ≤ 18)
    (val : Bool → BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (hx : ∀ b, execInstPure i (U b) = wrS d (val b) ((U b).pc + 4#64) (U b))
    (h : DAt p s R (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) →
      TReach k St (fun b => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) Q) :
    TReach k St U Q := by
  have epc : ∀ b, (U b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := fun b => by
    rw [hU.pc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      Nat.add_assoc]
  refine tstepA _ o i (fun b u => wrS d (val b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) u)
    hdec rfl ho h4 hi hcov hbase (fun b => hU.inv.good b) hU.pc
    (fun b => not_stop htl (hU.inv.good b).2.1 (by rw [hU.pc b]; exact hnl.1)
      (by rw [hU.pc b]; exact hnl.2)) (fun b => by rw [hx b, epc b]) (h ?_)
  have n27 : d ≠ 27#5 := fun e => by rw [e] at hd; simp at hd
  refine ⟨?_, fun b => rfl, fun b j h1 h2 h27 => ?_, fun b => ?_⟩
  · exact callInv_regs hU.inv (fun b => (U b).regs.write d (val b)) _ (fun j hj => by
      have nd : j ≠ d := fun e => hj (by rw [e]; exact hd)
      simp only [rd_write, nd, if_false]
      exact hU.inv.low.1 j (by simpa [drvSec] using hj))
  · have nd : j ≠ d := fun e => by rw [e] at h1; omega
    simp only [wrS, rd_write, nd, if_false]; exact hU.cs b j h1 h2 h27
  · simp only [wrS, rd_write, Ne.symm n27, if_false]; exact hU.x27 b

theorem pstep (htl : TokLike St) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    {U : Bool → State} (hU : DAt p s R (BitVec.ofNat 64 (0x1001000 + o)) U)
    (hx : ∀ b, execInstPure i (U b) = pcS ((U b).pc + 4#64) (U b))
    (h : DAt p s R (BitVec.ofNat 64 (0x1001000 + (o + 4)))
        (fun b => pcS (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) →
      TReach k St (fun b => pcS (BitVec.ofNat 64 (0x1001000 + (o + 4))) (U b)) Q) :
    TReach k St U Q := by
  have epc : ∀ b, (U b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := fun b => by
    rw [hU.pc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      Nat.add_assoc]
  refine tstepA _ o i (fun b u => pcS (BitVec.ofNat 64 (0x1001000 + (o + 4))) u)
    hdec rfl ho h4 hi hcov hbase (fun b => hU.inv.good b) hU.pc
    (fun b => not_stop htl (hU.inv.good b).2.1 (by rw [hU.pc b]; exact hnl.1)
      (by rw [hU.pc b]; exact hnl.2)) (fun b => by rw [hx b, epc b]) (h ?_)
  exact ⟨callInv_regs hU.inv (fun b => (U b).regs) _
      (fun j hj => hU.inv.low.1 j (by simpa [drvSec] using hj)),
    fun b => rfl, fun b j h1 h2 h27 => hU.cs b j h1 h2 h27, fun b => hU.x27 b⟩

theorem exec_adr (s : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d (s.pc + off), pc := s.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem slot_mainFrame {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainFrame p a := by
  have := slot_mainLocals h48 h
  unfold MainLocals InRange mainLocalsSize at this
  unfold MainFrame InRange mainFrameSize
  omega

theorem rOk_slot {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {u : State}
    (hd : DrvMem H E env p u) : ROk p (slot p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := slot_mainFrame h48 ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

end Q786

end
end

section
section
/-!
# q786: the dispatch's last probes (`taglen:` with its `stur`, `query:`, `err`, `clear`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- The state after an 8-byte store. -/
def stS (ea v pc : BitVec 64) (s : State) : State := { s with mem := s.mem.write64 ea v, pc := pc }

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `x29` at any point of the dispatch. -/
theorem dAt_x29 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 29#5 = p.sp + 0xa0#64 := by
  rw [hU.cs b 29#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.1

/-- `x24` at any point of the dispatch. -/
theorem dAt_x24 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 24#5 = BitVec.ofNat 64 p.i := by
  rw [hU.cs b 24#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.1

theorem exec_adr' (s : State) (d : BitVec 5) (off v : BitVec 64) (hd : (d == 31#5) = false)
    (h : s.pc + off = v) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_adr _ _ _ hd, h]

end Q786

end
end

section
section
/-!
# q786: a token that stops at `main`'s epilogue with `p' = p`

`epi_goal`: from the dispatch invariant at `mainEpilogue` with `x0` equal in both runs, the
token's goal `TokGoal` holds with the next parameter `p` (nothing allocated, nothing freed).
`malformed`: the malformed-token exit (`mov w0, #2` at `0x1002948`, then the epilogue).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem lowEq_exit {p : DrvArgs} {u v : State} (h : LowEq (drvSec p false) u v)
    (h0 : u.regs.read 0 = v.regs.read 0) : LowEq (drvSec p true) u v := by
  obtain ⟨l1, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : i = 0#5
  · subst e; exact h0
  · exact l1 i (fun h' => hi (by simp only [drvSec] at h' ⊢; exact ⟨h'.1, fun ⟨_, e'⟩ => e e'⟩))

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: M17 (`drvOk_of_families`) from the dispatch and one lemma per command

`dispatch` runs a token from the loop head through `main`'s whole dispatch chain (16 `strncmp`
and 2 `strcmp` probes, the `stur` of the token index) to each command's code, and proves the
malformed-token exit outright. `drvOk_of_families'` assembles M17 from `dispatch` and the
command lemmas `cmd_*`, each the token's contract from its command's first instruction.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-! ## The commands (blueprint: each is the token's contract from its command's code) -/

end Q786

end
end

section
section
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `TokGoal` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

end Q788

end
end

section
section
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

end Q788

end
end

section
section
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


end Q788

end
end

section
section
/-!
# q788: the `write(1, buf, 8)` call inside `write_u64`, and `write_u64` from `main`
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q788

end
end

section
section
/-!
# q788: leaf calls from `main` (`CtxOk.aeadFn`, `CtxOk.query`), and `write_u64` with its frame
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `CallInv` from the current states themselves (an empty extra frame). -/
theorem callInv_self {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) : CallInv p S S (fun _ => False) :=
  ⟨h.good, h.il, h.sp, h.envok, fun b => memFrame_refl _ _, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ => rfl, h.low⟩

end Q788

end
end

section
section
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: `aead_of` (`0x1003808`), the `query:` command's AEAD from its letter

```
1003808 and w8, w0, #0xff        100381c b 0x1003a7c   (EVP_aead_chacha20_poly1305)
100380c cmp w8, #0x78            1003820 b 0x1003a88   (EVP_aead_xchacha20_poly1305)
1003810 b.eq 0x1003820           1003824 mov x0, xzr
1003814 cmp w8, #0x63            1003828 ret
1003818 b.ne 0x1003824
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop}

end Q788

end
end

section
section
/-!
# q788: one round of the `query:` command: `bl EVP_AEAD_<getter>`, `bl write_u64`

From `0x1002390` on, the command calls each of the four getters on the AEAD (kept in `x24`) and
writes the result with `write_u64`; `QI` is what holds between the rounds.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem slot_not_scr (h48 : p.sp.toNat + 0x80 ≤ 2 ^ 64) (i : Nat) (hi : i < 8) :
    ¬ DrvScratch p (p.sp + 0x70#64 + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow
  have : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [this]; omega

end Q788

end
end

section
section
/-!
# q788: the `query:` command (`0x1002374`)

```
1002374 ldrb w0, [x27, #6]        1002390 bl EVP_AEAD_key_length      ...
1002378 cbz w0, malformed         1002394 bl write_u64                10023c0 bl EVP_AEAD_max_tag_len
100237c bl aead_of                1002398 cbz w0, exit(2)             10023c4 bl write_u64
1002380 cbz x0, malformed         100239c mov x0, x24                 10023c8 cbnz w0, next token
1002384 ldrb w8, [x27, #7]        10023a0 bl EVP_AEAD_nonce_length    10023cc b exit(2)
1002388 cbnz w8, malformed        ...
100238c mov x24, x0
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: the dispatch's last probes with the loop index in its slot

q786's `DAt p s (slot p)` lets the slot at `p.sp + 0x70` hold anything. The `taglen:` probe's
`stur x24, [x29, #-0x30]` (`0x10018bc`) stores the index there, and the later probes keep it:
each inner call is run with the call states themselves as the frame's origin (`callInv_self`),
so its continuation sees that only the scratch stack changed (`callInv_comb`).
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The loop index in its slot. -/
def SlotAt (p : DrvArgs) (V : Bool → State) : Prop :=
  ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i

/-- Compose a call's frame (from `S`, the scratch stack only) with the frame up to `S`. -/
theorem callInv_comb {s₀ S U : Bool → State} {R : BitVec 64 → Prop}
    (h1 : CallInv p s₀ S R) (h2 : CallInv p S U (fun _ => False)) : CallInv p s₀ U R :=
  ⟨h2.good, h2.il, h2.sp, h2.envok,
    fun b => memFrame_mono (memFrame_trans (h1.fr b) (h2.fr b)) (fun a ha => by
      rcases ha with ha | ha | ha
      · exact ha
      · exact Or.inl ha
      · exact ha.elim),
    fun b a => ⟨(h2.pv b a).1.trans (h1.pv b a).1, (h2.pv b a).2.trans (h1.pv b a).2⟩,
    fun b => (h2.os b).trans (h1.os b), fun b => (h2.tp b).trans (h1.tp b), h2.low⟩

theorem slotAt_frame {S U : Bool → State} (h48 : p.sp.toNat + 0x80 ≤ 2 ^ 64)
    (h2 : CallInv p S U (fun _ => False)) (hs : SlotAt p S) : SlotAt p U := fun b => by
  rw [← hs b]
  exact read64_congr (P := fun a => ¬ DrvScratch p a)
    (fun a ha => (h2.fr b a (fun h => h.elim ha False.elim)).2.2) _ (fun i hi => slot_not_scr h48 i hi)

theorem stk_of {s₀ S : Bool → State} {R : BitVec 64 → Prop} (h : CallInv p s₀ S R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a) :
    ∀ b a, DrvScratch p a → IsRw (S b).mem a ∧ ¬ InImage a := fun b a ha =>
  ⟨isRw_of_pv (h.pv b a).1 (h.pv b a).2 (hstk b a ha).1, (hstk b a ha).2⟩

theorem h48_of {s : Bool → State} (he : TokEntry H E C env p s) : p.sp.toNat + 0x80 ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  simp only [mainFrameSize] at h48; omega

/-- `probeD` keeping the slot. -/
theorem probeDS {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (htl : TokLike St)
    (o : Nat) (lit : BitVec 12) (n16 : BitVec 16) (offbl offcb : BitVec 64) (v : Bytes)
    (hdec0 : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0))
    (hdec1 : decode (word (o + 4)) = some (.adr true (.gpr 1#5) 0xfffffffffffff000#64))
    (hdec2 : decode (word (o + 8)) = some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) lit false))
    (hdec3 : decode (word (o + 12)) = some (.moveWide .W32 .MOVZ (.gpr 2#5) n16 0))
    (hdec4 : decode (word (o + 16)) = some (.bl offbl))
    (hdec5 : decode (word (o + 20)) = some (.cbz .W32 false (.gpr 0#5) offcb))
    (ho : o + 24 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : ∀ j, j < 6 → BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + o + 4 * j) ≠ mainEpilogue)
    (hadrp : (BitVec.ofNat 64 (0x1001000 + o + 4) &&& 0xfffffffffffff000#64) +
      0xfffffffffffff000#64 = 0x1000000#64)
    (hbl : BitVec.ofNat 64 (0x1001000 + o + 4 * 4) + offbl = strncmpAddr)
    (hret : BitVec.ofNat 64 (0x1001000 + o + 4 * 5) ∈ returnSites strncmpAddr)
    (hvl : lit.toNat + v.length + 1 ≤ 0x1000)
    (hv : (List.range (v.length + 1)).map (fun j => scriptElfAt (lit.toNat + j)) = v ++ [0#8])
    (hnz : ∀ c ∈ v, c ≠ 0#8)
    {U : Bool → State} (hU : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + o)) U) (hsU : SlotAt p U)
    (hyes : ∀ V : Bool → State, DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + o + 4 * 5) + offcb) V →
      SlotAt p V →
      (tokStr p ++ [0#8]).take n16.toNat = (v ++ [0#8]).take n16.toNat → TReach k St V Q)
    (hno : ∀ V : Bool → State, DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + o + 4 * 6)) V →
      SlotAt p V →
      (tokStr p ++ [0#8]).take n16.toNat ≠ (v ++ [0#8]).take n16.toNat → TReach k St V Q) :
    TReach k St U Q := by
  have hR := rOk_slot (tokEntry_drvMem he false)
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have h48 := h48_of he
  have hla : (0x1000000#64 + lit.setWidth 64) = 0x1000000#64 + BitVec.ofNat 64 lit.toNat := by
    rw [setWidth_12]
  refine probe hm htl (stk_of hU.inv hstk') hlo hsp48 hal o lit n16 offbl offcb hdec0 hdec1 hdec2
    hdec3 hdec4 hdec5 ho h4 hnl hadrp hbl hret (callInv_self hU.inv) hU.pc (tokAddr p) hU.x27
    (tokStr p) v (tok_at he hR hU.inv) (fun b => by rw [hla]; exact lit_at he hU.inv b _ v hvl hv hnz)
    (tok_pub hH he) (by rw [hla]; exact lit_pub hH he _ _ (by omega))
    (fun V hV hpc hcs hm' => hyes V (dAt_of hU (callInv_comb hU.inv hV) hpc hcs)
      (slotAt_frame h48 hV hsU) hm')
    (fun V hV hpc hcs hm' => hno V (dAt_of hU (callInv_comb hU.inv hV) hpc hcs)
      (slotAt_frame h48 hV hsU) hm')

/-- The `query:` probe, keeping the slot. -/
theorem probeQueryS {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (htl : TokLike St)
    (hq : ∀ V : Bool → State, DAt p s (slot p) 0x1002374#64 V → SlotAt p V →
      (tokStr p ++ [0#8]).take 6 = (litQuery ++ [0#8]).take 6 → TReach k St V Q)
    (hnext : ∀ V : Bool → State, DAt p s (slot p) 0x10018dc#64 V → SlotAt p V → TReach k St V Q)
    {U : Bool → State} (hU : DAt p s (slot p) 0x10018c4#64 U) (hsU : SlotAt p U) : TReach k St U Q :=
  probeDS hm hH he htl 0x8c4 0x245#12 6#16 0xc180#64 0xa9c#64
    litQuery rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (dAt_pc hU (by decide)) hsU
    (fun V hV hs hmt => hq V (dAt_pc hV (by decide)) hs hmt)
    (fun V hV hs _ => hnext V (dAt_pc hV (by decide)) hs)

/-- The `taglen:` probe; its `stur` puts the index in the slot. -/
theorem probeTaglenS {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (htl : TokLike St)
    (htag : ∀ V : Bool → State, DAt p s (slot p) 0x1002318#64 V → SlotAt p V →
      (tokStr p ++ [0#8]).take 7 = (litTaglen ++ [0#8]).take 7 → TReach k St V Q)
    (hnext : ∀ V : Bool → State, DAt p s (slot p) 0x10018c4#64 V → SlotAt p V → TReach k St V Q)
    {U : Bool → State} (hU : DAt p s (slot p) 0x10018a8#64 U) : TReach k St U Q := by
  have hR := rOk_slot (tokEntry_drvMem he false)
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  have hU0 : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + 0x8a8)) U := dAt_pc hU (by decide)
  refine dstep htl 0x8a8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0) 0#5
    (by decide) (fun _ => tokAddr p) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) hU0 (fun b => by rw [exec_movx _ _ _ rfl rfl, hU.x27 b]; rfl) ?_
  intro hU1
  refine dstep htl (0x8a8 + 4) (.adr true (.gpr 1#5) 0xfffffffffffff000#64) 1#5
    (by decide) (fun _ => 0x1000000#64) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) hU1 (fun b => exec_adrp _ _ _ 0x1000000#64 rfl (by rw [hU1.pc b]; rfl)) ?_
  intro hU2
  refine dstep htl (0x8a8 + 4 + 4) (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x214#12 false) 1#5
    (by decide) (fun _ => 0x1000000#64 + BitVec.ofNat 64 0x214) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hU2
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl]; simp [wrS, rd_write]) ?_
  intro hU3
  refine dstep htl (0x8a8 + 4 + 4 + 4) (.moveWide .W32 .MOVZ (.gpr 2#5) 7#16 0) 2#5
    (by decide) (fun _ => len64 7) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) hU3 (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  intro hU4
  refine bl_strncmp hm htl (stk_of hU4.inv hstk') hlo hsp48 hal (0x8a8 + 4 + 4 + 4 + 4) 0xc19c rfl (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (callInv_self hU4.inv) hU4.pc (tokAddr p)
    (0x1000000#64 + BitVec.ofNat 64 0x214) 7 (by decide)
    (fun b => by simp [wrS, rd_write]) (fun b => by simp [wrS, rd_write])
    (fun b => by simp [wrS, rd_write]) (tokStr p) litTaglen
    (tok_at he hR hU4.inv)
    (fun b => lit_at he hU4.inv b 0x214 litTaglen (by decide) (by decide +kernel) (by decide))
    (tok_pub hH he) (lit_pub hH he _ _ (by decide)) ?_
  intro V hV hVpc hVcs hret0 hx0
  have hVc := callInv_comb hU4.inv hV
  have hdV := dAt_of hU4 hVc hVpc hVcs
  -- stur x24, [x29, #-0x30]
  let ea := p.sp + 0x70#64
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have hean : ea.toNat = p.sp.toNat + 0x70 := by
    simp only [ea, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [mainFrameSize] at h48
    omega
  have hea : ∀ i, i < 8 → slot p (ea + BitVec.ofNat 64 i) := fun i hi => by
    have e1 : (ea + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
      rw [toNat_add_ofNat ea i (by rw [hean]; simp only [mainFrameSize] at h48; omega), hean]
    have hb : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := hean
    unfold slot InRange
    rw [e1, hb]
    omega
  have hw : ∀ b, RwN (V b).mem ea 8 := fun b i hi => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
    have := (hreg _ (Or.inl (slot_mainFrame h48 (hea i hi)))).2
    exact isRw_of_pv (hVc.pv b _).1 (hVc.pv b _).2 this
  have hW := callInv_store hVc ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0x8bc) + 4#64) hw hea (fun i hi => (hR _ (hea i hi)).2)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x8bc)) 0x8bc .X64 (.gpr 24#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) ea (fun _ => BitVec.ofNat 64 p.i)
    rfl rfl (by decide) (by decide) hVc.good hVpc
    (fun b => not_stop htl (hV.good b).2.1 (by rw [hVpc b]; decide) (by rw [hVpc b]; decide))
    (fun _ => rfl) (fun b => ?_) hw (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    rw [dAt_x29 he hdV b, BitVec.add_assoc]; rfl
  · simp only [CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
      Bool.false_eq_true, if_false]
    exact dAt_x24 he hdV b
  have hdW : DAt p s (slot p) (BitVec.ofNat 64 (0x1001000 + 0x8c0))
      (fun b => stS ea (BitVec.ofNat 64 p.i) (BitVec.ofNat 64 (0x1001000 + 0x8bc) + 4#64) (V b)) :=
    ⟨hW, fun b => show BitVec.ofNat 64 (0x1001000 + 0x8bc) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x8c0) by decide, fun b i h1 h2 h27 => hdV.cs b i h1 h2 h27, fun b => hdV.x27 b⟩
  have hsW : SlotAt p (fun b => stS ea (BitVec.ofNat 64 p.i)
      (BitVec.ofNat 64 (0x1001000 + 0x8bc) + 4#64) (V b)) :=
    fun b => read64_write64_same _ _ _
  refine TReach.congr (S' := fun b => stS ea (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0x8bc) + 4#64) (V b)) (fun b => rfl) ?_
  refine cbr htl 0x8c0 false 0xa58 rfl (by decide) (by decide) (by decide) hdW.inv hdW.pc hx0
    (fun hX hz => htag _ (dAt_of hdW hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x8c0) + 0xa58#64 = 0x1002318#64 by decide)
      (fun _ _ _ _ => rfl)) hsW (hret0.mp (hz.mpr rfl)))
    (fun hX hz => hnext _ (dAt_of hdW hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x8c0) + 4#64 = 0x10018c4#64 by decide)
      (fun _ _ _ _ => rfl)) hsW)

/-- The `err` probe, keeping the slot. -/
theorem probeErrS {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (htl : TokLike St)
    (herr : ∀ V : Bool → State, DAt p s (slot p) 0x1002610#64 V → SlotAt p V → tokStr p = litErr →
      TReach k St V Q)
    (hnext : ∀ V : Bool → State, DAt p s (slot p) 0x10018f0#64 V → SlotAt p V → TReach k St V Q)
    {U : Bool → State} (hU : DAt p s (slot p) 0x10018dc#64 U) (hsU : SlotAt p U) : TReach k St U Q := by
  have hR := rOk_slot (tokEntry_drvMem he false)
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  refine dstep htl 0x8dc (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0) 0#5
    (by decide) (fun _ => tokAddr p) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) (dAt_pc hU (by decide)) (fun b => by rw [exec_movx _ _ _ rfl rfl, hU.x27 b]; rfl) ?_
  intro hU1
  refine pstep htl (0x8dc + 4) .nop rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) hU1 (fun b => rfl) ?_
  intro hU2
  refine dstep htl (0x8dc + 4 + 4) (.adr false (.gpr 1#5) 0xffffffffffffe9de#64) 1#5
    (by decide) (fun _ => 0x1000000#64 + BitVec.ofNat 64 0x2c2) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hU2
    (fun b => exec_adr' _ _ _ _ rfl (by rw [hU2.pc b]; decide)) ?_
  intro hU3
  refine bl_strcmp hm htl (stk_of hU3.inv hstk') hlo hsp48 hal (0x8dc + 4 + 4 + 4) 0xc144 rfl (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (callInv_self hU3.inv) hU3.pc (tokAddr p)
    (0x1000000#64 + BitVec.ofNat 64 0x2c2)
    (fun b => by simp [wrS, pcS, rd_write]) (fun b => by simp [wrS, pcS, rd_write])
    (tokStr p) litErr (tok_at he hR hU3.inv)
    (fun b => lit_at he hU3.inv b 0x2c2 litErr (by decide) (by decide +kernel) (by decide))
    (tok_pub hH he) (lit_pub hH he _ _ (by decide)) ?_
  intro V hV hVpc hVcs hret0 hx0
  have hVc := callInv_comb hU3.inv hV
  have hdV := dAt_of hU3 hVc hVpc hVcs
  have hsV : SlotAt p V := slotAt_frame (h48_of he) hV hsU
  refine cbr htl 0x8ec false 0xd24 rfl (by decide) (by decide) (by decide) hVc hVpc hx0
    (fun hX hz => herr _ (dAt_of hdV hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x8ec) + 0xd24#64 = 0x1002610#64 by decide)
      (fun _ _ _ _ => rfl)) hsV (hret0.mp (hz.mpr rfl)))
    (fun hX hz => hnext _ (dAt_of hdV hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x8ec) + 4#64 = 0x10018f0#64 by decide)
      (fun _ _ _ _ => rfl)) hsV)

/-- The `clear` probe, keeping the slot. -/
theorem probeClearS {prog : Program} {k : State → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} {s : Bool → State}
    (hm : MemOk (kernelProgram k)) (hH : HeapOk_v2 prog H) (he : TokEntry H E C env p s)
    (htl : TokLike St)
    (hclear : ∀ V : Bool → State, DAt p s (slot p) 0x1001904#64 V → SlotAt p V → tokStr p = litClear →
      TReach k St V Q)
    (hbad : ∀ V : Bool → State, DAt p s (slot p) 0x1002948#64 V → SlotAt p V → TReach k St V Q)
    {U : Bool → State} (hU : DAt p s (slot p) 0x10018f0#64 U) (hsU : SlotAt p U) : TReach k St U Q := by
  have hR := rOk_slot (tokEntry_drvMem he false)
  obtain ⟨hstk, hlo, hsp48, hal⟩ := stack_facts (tokEntry_drvMem he false)
  have hstk' : ∀ b a, DrvScratch p a → IsRw (s b).mem a ∧ ¬ InImage a :=
    fun b => (stack_facts (tokEntry_drvMem he b)).1
  refine dstep htl 0x8f0 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0) 0#5
    (by decide) (fun _ => tokAddr p) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) (dAt_pc hU (by decide)) (fun b => by rw [exec_movx _ _ _ rfl rfl, hU.x27 b]; rfl) ?_
  intro hU1
  refine dstep htl (0x8f0 + 4) (.adr true (.gpr 1#5) 0xfffffffffffff000#64) 1#5
    (by decide) (fun _ => 0x1000000#64) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (by decide) hU1 (fun b => exec_adrp _ _ _ 0x1000000#64 rfl (by rw [hU1.pc b]; rfl)) ?_
  intro hU2
  refine dstep htl (0x8f0 + 4 + 4) (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x2bc#12 false) 1#5
    (by decide) (fun _ => 0x1000000#64 + BitVec.ofNat 64 0x2bc) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hU2
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl]; simp [wrS, rd_write]) ?_
  intro hU3
  refine bl_strcmp hm htl (stk_of hU3.inv hstk') hlo hsp48 hal (0x8f0 + 4 + 4 + 4) 0xc130 rfl (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (callInv_self hU3.inv) hU3.pc (tokAddr p)
    (0x1000000#64 + BitVec.ofNat 64 0x2bc)
    (fun b => by simp [wrS, rd_write]) (fun b => by simp [wrS, rd_write])
    (tokStr p) litClear (tok_at he hR hU3.inv)
    (fun b => lit_at he hU3.inv b 0x2bc litClear (by decide) (by decide +kernel) (by decide))
    (tok_pub hH he) (lit_pub hH he _ _ (by decide)) ?_
  intro V hV hVpc hVcs hret0 hx0
  have hVc := callInv_comb hU3.inv hV
  have hdV := dAt_of hU3 hVc hVpc hVcs
  have hsV : SlotAt p V := slotAt_frame (h48_of he) hV hsU
  refine cbr htl 0x900 true 0x1048 rfl (by decide) (by decide) (by decide) hVc hVpc hx0
    (fun hX _ => hbad _ (dAt_of hdV hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x900) + 0x1048#64 = 0x1002948#64 by decide)
      (fun _ _ _ _ => rfl)) hsV)
    (fun hX hz => hclear _ (dAt_of hdV hX
      (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x900) + 4#64 = 0x1001904#64 by decide)
      (fun _ _ _ _ => rfl)) hsV (hret0.mp (hz.mpr rfl)))

end Q788

end
end

section
section
/-!
# q810: M17 v2 (`drvOk_of_families_v3`) from the thirteen `cmd_*_v2` statements

The dispatch (q786/q788, generic in the goal) run with the goal `TokGoal_v2`; the malformed-token
exit keeps the operating-system state, so standard input's position stays bounded.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788

namespace Q810D

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem toV1 {s : Bool → State} (he : TokEntry_v2 H E C env p s) :
    TokEntry H E C env p s :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun b => (he.2.2.2.2.1 b).1, he.2.2.2.2.2⟩

theorem spos {s : Bool → State} (he : TokEntry_v2 H E C env p s) (b : Bool) :
    StdinPos p (s b) := (he.2.2.2.2.1 b).2

/-- `epi_goal` for `TokGoal_v2`: the operating-system state is unchanged, so `p.pos` stays at most
standard input's length. -/
theorem epi_goal_v2 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s V : Bool → State}
    (he : TokEntry_v2 H E C env p s) (hV : CallInv p s V (slot p))
    (hpc : ∀ b, (V b).pc = mainEpilogue) (h0 : (V false).regs.read 0 = (V true).regs.read 0) :
    TokGoal_v2 H E C env p s V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem (toV1 he) false
  have run : ∀ b, (V b).status = .Running := fun b => (hV.good b).2.1
  have post : ∀ b, TokPost_v2 H E C env p p (s b) (V b) := by
    intro b
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have hd := tokEntry_drvMem (toV1 he) b
      have hos := hV.os b
      refine ⟨⟨memFrame_mono (hV.fr b) (fun a ha => ?_), hV.tp b, by rw [hos], by rw [hos],
        by rw [hos], fun fd _ _ => by rw [hos], by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        ?_, fun h => absurd ((hpc b).symm.trans h) (by decide)⟩
      · rcases ha with ha | ha
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (slot_mainLocals h48 ha))))
      · rw [(hV.good b).2.2, (tokEntry_drvAt (toV1 he) b).2.1]
      · refine drvMem_of_frame hH hE hd (run b) (by rw [hV.sp b, hd.2.1]) (hV.pv b)
          (fun a ha => ((hV.fr b) a (fun h => ha ?_)).2.2) hos (hV.tp b)
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl (slot_mainFrame h48 h)
    · show p.pos ≤ (V b).os.fs.stdin.length
      rw [hV.os b]; exact spos he b
  refine ⟨hV.il false, hV.il true, p, ?_, post false, post true⟩
  unfold drvSecOut
  rw [if_pos (run false), hpc false, decide_eq_true rfl]
  exact lowEq_exit hV.low h0

/-- The malformed-token exit (`mov w0, #2` at `0x1002948`, then the epilogue), for `TokGoal_v2`. -/
theorem malformed_v2 {prog : Program} {k : State → State} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry_v2 H E C env p s)
    {U : Bool → State} (hU : DAt p s (slot p) 0x1002948#64 U) :
    TReach k (fun b => TokStop (s b)) U (TokGoal_v2 H E C env p s) := by
  refine dstep (tokLike_tokStop s) 0x1948 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) 0#5
    (by decide) (fun _ => (2#16 : BitVec 16).zeroExtend 64) rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (by decide) (dAt_pc hU (by decide))
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  intro hV
  have epc : ∀ b, (wrS 0#5 ((2#16 : BitVec 16).zeroExtend 64)
      (BitVec.ofNat 64 (0x1001000 + (0x1948 + 4))) (U b)).pc = mainEpilogue := fun b =>
    show BitVec.ofNat 64 (0x1001000 + (0x1948 + 4)) = mainEpilogue by decide
  refine TReach.done (fun b => Or.inl ⟨(hV.inv.good b).2.1, ?_, Or.inr (epc b)⟩)
    (epi_goal_v2 hH hE he hV.inv epc (by simp [wrS, rd_write]))
  rw [hV.inv.sp b, (tokEntry_drvMem (toV1 he) b).2.1]

theorem drvOk_of_treach_v2 (k : State → State)
    (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop)
    (h : ∀ env p s, TokEntry_v2 H E C env p s →
      TReach k (fun b => TokStop (s b)) s (TokGoal_v2 H E C env p s)) :
    DrvOk_v2 (kernelProgram k) H E C := by
  intro env
  refine ctRun_of_runs k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  let s : Bool → State := fun b => if b then s₂ else s₁
  have hpc2 : s₂.pc = loopHead := h9.2.2.2.2.2.2.2.2.1 ▸ h1
  have hst2 : s₂.status = .Running := h9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2
  obtain ⟨tr, S', hr, he, hil1, hil2, w, hl, hp1, hp2⟩ := h env p s
    ⟨fun b => by cases b <;> assumption, fun b => by cases b <;> assumption,
     fun b => by cases b <;> assumption, fun b => by cases b <;> assumption,
     fun b => by cases b <;> assumption, h9⟩
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, he, hil1, hil2, w, hl, hp1, hp2⟩

/-- A token from the loop head, through the dispatch, to its command (or the malformed exit). -/
theorem dispatch_v2 {k : State → State} {s : Bool → State} (hm : MemOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he2 : TokEntry_v2 H E C env p s)
    (c_new : Cmd_v2 k H E C env p s 0x100190c#64 (Pre p 4 litNew ∨ Pre p 5 litInit ∨ Pre p 6 litInitd))
    (c_seal : Cmd_v2 k H E C env p s 0x1001a88#64 (Pre p 5 litSeal))
    (c_open : Cmd_v2 k H E C env p s 0x1001ba0#64 (Pre p 5 litOpen))
    (c_scatter : Cmd_v2 k H E C env p s 0x1001c3c#64 (Pre p 8 litScatter))
    (c_gather : Cmd_v2 k H E C env p s 0x1001ef4#64 (Pre p 7 litGather))
    (c_sealv : Cmd_v2 k H E C env p s 0x1002130#64 (Pre p 6 litSealv))
    (c_openv : Cmd_v2 k H E C env p s 0x1002140#64 (Pre p 6 litOpenv))
    (c_openvd : Cmd_v2 k H E C env p s 0x1002254#64 (Pre p 7 litOpenvd))
    (c_slotop : Cmd_v2 k H E C env p s 0x1002150#64 (Pre p 5 litZero ∨ Pre p 5 litFree ∨ Pre p 5 litAead ∨ Pre p 6 litGetiv))
    (c_taglen : CmdS_v2 k H E C env p s 0x1002318#64 (Pre p 7 litTaglen))
    (c_query : CmdS_v2 k H E C env p s 0x1002374#64 (Pre p 6 litQuery))
    (c_err : CmdS_v2 k H E C env p s 0x1002610#64 (tokStr p = litErr))
    (c_clear : CmdS_v2 k H E C env p s 0x1001904#64 (tokStr p = litClear))
    : TReach k (fun b => TokStop (s b)) s (TokGoal_v2 H E C env p s) := by
  have he := toV1 he2
  have hR := rOk_slot (tokEntry_drvMem he false)
  have htl := tokLike_tokStop s
  refine head hm hH he hR htl he.2.2.2.1 (fun V hV h => c_new V hV (Or.inl h)) (fun V hV _ => ?_)
  refine probes13 hm hH he hR htl
    (fun V hV h => c_new V hV (Or.inr (Or.inl h))) (fun V hV h => c_new V hV (Or.inr (Or.inr h)))
    c_seal c_open c_scatter c_gather c_sealv c_openv c_openvd
    (fun V hV h => c_slotop V hV (Or.inl h)) (fun V hV h => c_slotop V hV (Or.inr (Or.inl h)))
    (fun V hV h => c_slotop V hV (Or.inr (Or.inr (Or.inl h))))
    (fun V hV h => c_slotop V hV (Or.inr (Or.inr (Or.inr h)))) (fun V hV => ?_) hV
  refine probeTaglenS hm hH he htl c_taglen (fun V hV hs => ?_) hV
  refine probeQueryS hm hH he htl c_query (fun V hV hs => ?_) hV hs
  refine probeErrS hm hH he htl c_err (fun V hV hs => ?_) hV hs
  exact probeClearS hm hH he htl c_clear (fun V hV _ => malformed_v2 hH hE he2 hV) hV hs

end Q810D

theorem ChachaPolyCt.drvOk_of_families_v2_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk_v2 (kernelProgram k) HInv EInv CInv := by
  intro k hk H E C hH hE hO hC
  refine Q810D.drvOk_of_treach_v2 k H E C fun env p s he => ?_
  exact Q810D.dispatch_v2 (memOk k hk) hH hE he
    (cmd_new_v3 k hk H E C hH hE hO hC env p s he) (cmd_seal_v3 k hk H E C hH hE hO hC env p s he) (cmd_open_v3 k hk H E C hH hE hO hC env p s he) (cmd_scatter_v3 k hk H E C hH hE hO hC env p s he) (cmd_gather_v3 k hk H E C hH hE hO hC env p s he) (cmd_sealv_v3 k hk H E C hH hE hO hC env p s he) (cmd_openv_v3 k hk H E C hH hE hO hC env p s he) (cmd_openvd_v3 k hk H E C hH hE hO hC env p s he) (cmd_slotop_v3 k hk H E C hH hE hO hC env p s he) (cmd_taglen_v3 k hk H E C hH hE hO hC env p s he) (cmd_query_v3 k hk H E C hH hE hO hC env p s he) (cmd_err_v3 k hk H E C hH hE hO hC env p s he) (cmd_clear_v3 k hk H E C hH hE hO hC env p s he)

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk_v2 (kernelProgram k) HInv EInv CInv := by
  apply ChachaPolyCt.drvOk_of_families_v2_dev <;> assumption

end
