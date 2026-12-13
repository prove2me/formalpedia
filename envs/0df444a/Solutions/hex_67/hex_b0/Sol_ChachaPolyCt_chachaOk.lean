-- Prove2me | solution 1 for ChachaPolyCt.chachaOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:20.946959+00:00
-- url     : https://prove2.me/submissions/2a52ba48-8166-4c09-ac59-4d75a778b84a

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_08.hex_9f.Thm_Q772_Poly_ex_cmpi_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_78.hex_07.Thm_Q772_code_of_loaded_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_c3.hex_9b.Thm_Q783_ChN_loop_q809l
import Theorems.hex_64.hex_81.Thm_Q783_pro_ok_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
import Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
import Theorems.hex_25.hex_91.Thm_Q794N_kmi_q809l
import Theorems.hex_ae.hex_7e.Thm_Q794N_loop256_q809l
import Theorems.hex_13.hex_aa.Thm_Q794N_path512_q809l

section
-- module Solutions.Q809L.Q772.Common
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
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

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

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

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
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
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
    rw [toNat_add_of_q809l gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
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

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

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

end Q772
end

section
-- module Solutions.Q809L.Q794.Bridge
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

/-- As `plainCall_of_runs`, keeping `EnvOk` of the entry states (for a caller of other calls). -/
theorem plainCall_of_runsE (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ →
      ImageLoaded s₂ → ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ → EnvOk s₁ → EnvOk s₂ →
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
  obtain ⟨e7, a7⟩ := h7
  obtain ⟨e8, a8⟩ := h8
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl, ⟨d1, q1⟩, ⟨d2, q2⟩⟩ :=
    H p s₁ s₂ h1 h2 h3 h4 h5 h6 e7 e8 a7 a8 h9
  exact ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl,
    ⟨envKept_of_plain a7.2.2.2.1 q1.1, d1, q1⟩, ⟨envKept_of_plain a8.2.2.2.1 q2.1, d2, q2⟩⟩

end Q794
end

section
-- module Solutions.Q809L.Q772.CopyBase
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

theorem off_of_out (d : BitVec 64) (o k j : Nat) (h : j < o ∨ o + k ≤ j) (ho : o + k < 2 ^ 63)
    (hj : j < 2 ^ 63) : Off (d + BitVec.ofNat 64 j) (d + BitVec.ofNat 64 o) k := by
  unfold Off
  have e : d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 o)
      = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem mk_ofState (s : State) : mk s (ofState s) s.pc = s := rfl

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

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

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = zx (lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (zx (lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_addi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n + imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_subi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n - imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, subc64]
  exact w64 E V pc pc' d _ hd hpc

include hm

theorem ex_add32 (a : Nat) (x : BitVec 32) (hx : x = lo32 (V.r n) + (lo32 (V.r m) <<< (a % 32))) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL a = zx (lo32 (V.r m) <<< (a % 32)) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL a) = _
    rw [lo32_zx_q809l]; rfl
  simp only [execInstPure, execAddSubShift, r32 E V pc n hn, r32 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) <<< (a % 32)))) false).1)))) pc' = _
  rw [lo32_zx_q809l, lo32_zx_q809l, lo32_zx_q809l, addc32, hx]

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyClose
/-!
# q772 Poly1305: the closing step shared by the three contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem leaf_finish {k : State → State} {E : Bool → State} {sec : Secrets} {stackLo : BitVec 64}
    {sh : PlainShape} {extra : Bool → State → Prop}
    (hlow : LowEq sec (E false) (E true))
    (himg : ∀ b, ImageLoaded (E b)) (hrun : ∀ b, (E b).status = .Running)
    (hpre : ∀ b, PlainPre sec stackLo sh (E b))
    (hr : Reach k E E (fun T => ∀ b, Ret (Foot sh stackLo (E b).sp) (E b) (T b) ∧ extra b (T b))) :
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
        fun i h h' => by rw [(hf b).vregs i h h']⟩,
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
    rw [(hf false).vregs i h8.1 h8.2, (hf true).vregs i h8.1 h8.2]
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

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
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

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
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
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem alSp (E : State) (V : Vw) (pc off : BitVec 64) (h : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) (.Offset .sp off) = true := by
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [h]; rfl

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
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

theorem ne31 {d : BitVec 5} (h : (d != 31#5) = true) : (d == 31#5) = false := by
  simpa using h

theorem op_exec (o : Op) (h : o.ok = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure o.instr (mk E V pc) = mk E (o.f V) (pc + 4#64) := by
  cases o with
  | movw d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W32 .xzr = 0#64 := rfl
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, z, r32 E V pc m (ne31 h.2), s,
      evalLogical, BitVec.zero_or, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1) rfl]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  | lsr32 d n =>
    simp only [Op.ok, Bool.and_eq_true] at h
    simp only [Op.instr, Op.f, execInstPure, execBitfield, r64_q809l E V pc n (ne31 h.2), evalBitfield]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | movz d imm =>
    simp only [Op.ok] at h
    simp only [Op.instr, Op.f, execInstPure, execMoveWide]
    rw [w64 E V pc (pc + 4#64) d _ (ne31 h) rfl]
    simp
  | addi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_addi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | subi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_subi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | add32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add32 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl 0 _
      (by simp)
  | addLsr d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSR 32 = V.r m >>> 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | addLsl d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 32 = V.r m <<< 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | add64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add64 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl
  | eor64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | eor32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r32 E V pc n (ne31 h.1.2),
      r32 E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl]
    congr 3
    have e : zx (lo32 (V.r n)) ^^^ zx (lo32 (V.r m)) = zx (lo32 (V.r n) ^^^ lo32 (V.r m)) :=
      (BitVec.setWidth_xor ..).symm
    rw [e, show BitVec.truncate 32 (zx (lo32 (V.r n) ^^^ lo32 (V.r m))) = _ from lo32_zx_q809l _]
    exact lo32_zx_q809l _
  | neg d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, z, r64_q809l E V pc m (ne31 h.2), s,
      evalAddSub, Bool.false_eq_true, if_false, if_true, subc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | addSp d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
    have e : extendVal .W64 ((mk E V pc).readReg64 (.gpr m)) .UXTX 0 = V.r m := by
      show extendVal .W64 ((mk E V pc).readReg .W64 (.gpr m)) .UXTX 0 = _
      rw [r64_q809l E V pc m (ne31 h.2)]
      simp [extendVal]
    simp only [Op.instr, Op.f, execInstPure, execAddSubExt, r, e, evalAddSub,
      Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | nop => rfl

theorem op_cov (o : Op) : isDitCovered o.instr = true ∧ (∀ s s' : State, instEffectsBase s s' o.instr = []) ∧
    o.instr ≠ .system false 0#16 := by
  cases o <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

/-- Run a block of register-only instructions. -/
theorem kops {E : Bool → State} (hR : Run E s₀) (l : List Op) (hok : l.all Op.ok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V op => op.f V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q)
    (hsp : ∀ op ∈ l, ∀ W : Vw, (op.f W).sp = W.sp ∧ (op.f W).m = W.m) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_cov op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := hsp op List.mem_cons_self
    refine kpure_q809l hR (fun b => op.f (V b)) pcv (pcv + 4#64) o op.instr (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => op_exec op hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2]; exact hc b) (fun b n hn => ?_) ?_
      (fun op' h' => hsp op' (List.mem_cons_of_mem _ h'))
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (op :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

theorem op_sp_m : ∀ (op : Op) (W : Vw), (op.f W).sp = W.sp ∧ (op.f W).m = W.m := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-- `stp x_r1, x_r2, [sp, #off]!`. -/
theorem kstpPre {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.PreIndex .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setSp (setM (V b) (m' b)) ea) pc') Q)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → ea.toNat ≤ (s₀ b).sp.toNat)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PreIndex .sp off) = (ea, some (.sp, ea)) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PreIndex .sp off) = true := by
    intro b
    show (((V b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b (j : BitVec 5), (j == 31#5) = false →
      (mk (E b) (V b) pcv).readReg64 (.gpr j) = (V b).r j := fun b j hj => r64_q809l _ _ _ j hj
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp) hspf
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b r1 h1, rv b r2 h2, wz, hv1 b, hv2 b,
      hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Other register and control instructions -/

theorem ex_adr (E : State) (V : Vw) (pc off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) (mk E V pc) = mk E (setR V d (pc + off)) (pc + 4#64) := by
  simp only [execInstPure, Bool.false_eq_true, if_false]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

theorem ex_movsp (E : State) (V : Vw) (pc : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp 0x000#12 false) (mk E V pc)
      = mk E (setR V d V.sp) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64]
  rw [w64 E V pc (pc + 4#64) d _ hd rfl]
  simp

theorem ex_subsp (E : State) (V : Vw) (pc : BitVec 64) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) (mk E V pc)
      = mk E (setSp V (V.sp - imm.zeroExtend 64)) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, if_true,
    subc64]
  rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwRound
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem RaOut.seg (h : RaOut s₀) (pc : BitVec 64) (len : Nat) (h1 : 0x1008fe0 ≤ pc.toNat)
    (h2 : pc.toNat + 4 * len ≤ 0x1009360) :
    ∀ b n, n < len → pc + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
  intro b n hn
  have e := toNat_add_of_q809l pc (4 * n) (by omega)
  exact h _ (by omega) (by omega) b

theorem RaOut.at (h : RaOut s₀) (pc : BitVec 64) (h1 : 0x1008fe0 ≤ pc.toNat := by decide)
    (h2 : pc.toNat < 0x1009360 := by decide) : ∀ b, pc ≠ (s₀ b).regs.read 30 := h pc h1 h2

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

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

theorem readLe4 (m : Memory) (a : BitVec 64) : readLe m a 4 = (m.read32 a).toNat := by
  have e2 : a + 1#64 + 1#64 = a + 2#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; rfl
  have r : readLe m a 4 = (m.read8 a).toNat + 256 * ((m.read8 (a + 1#64)).toNat + 256 *
      ((m.read8 (a + 1#64 + 1#64)).toNat + 256 * ((m.read8 (a + 1#64 + 1#64 + 1#64)).toNat + 256 * 0))) := rfl
  rw [r, e2, e3]
  unfold Mem.read32
  simp only [BitVec.add_zero, toNat_append']
  omega

/-! ## The encryption, one block at a time -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- `stp x_r1, x_r2, [sp, #off]`. -/
theorem kstpS {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset .sp off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b (j : BitVec 5), (j == 31#5) = false →
      (mk (E b) (V b) pcv).readReg64 (.gpr j) = (V b).r j := fun b j hj => r64_q809l _ _ _ j hj
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b r1 h1, rv b r2 h2, wz, hv1 b, hv2 b,
      hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]


theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwPro
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the prologue (`0x1008fe0 .. 0x1009014`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- A doubleword of a byte buffer as two little-endian words. -/
theorem pkw (m : Memory) (a : BitVec 64) (len j : Nat) (h : 8 * j + 8 ≤ len) :
    m.read64 (a + BitVec.ofNat 64 (8 * j)) =
      pk (leWord (readBytes m a len) (2 * j)) (leWord (readBytes m a len) (2 * j + 1)) := by
  rw [read64_pk, leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega), Cx.fadd_q809l,
    show 4 * (2 * j) = 8 * j by omega, show 4 * (2 * j + 1) = 8 * j + 4 by omega]

/-- The rodata bytes of the ChaCha constants. -/
theorem rod (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 16) :
    s.mem.read8 (0x1000440#64 + BitVec.ofNat 64 i) = scriptElfAt (0x440 + i) ∧
      s.mem.perm (0x1000440#64 + BitVec.ofNat 64 i) = some (scriptImg.segments[0]'(by decide +kernel)).perm ∧
      s.mem.metaReadable (0x1000440#64 + BitVec.ofNat 64 i) = true := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x440 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x440 + i)
      = 0x1000440#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  exact ⟨this.2.2, this.1, this.2.1⟩

theorem rod_rb (s : State) (h : ImageLoaded s) : readBytes s.mem 0x1000440#64 16 = sigL := by
  unfold readBytes sigL
  exact List.map_congr_left fun i hi => (rod s h i (List.mem_range.mp hi)).1

theorem sig_w : leWord sigL 0 = 0x61707865#32 ∧ leWord sigL 1 = 0x3320646e#32 ∧
    leWord sigL 2 = 0x79622d32#32 ∧ leWord sigL 3 = 0x6b206574#32 := by decide +kernel

theorem rod_perm : (scriptImg.segments[0]'(by decide +kernel)).perm ≠ Perm.rw ∧
    (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel

theorem fr (m : Memory) (F v : BitVec 64) (a c : Nat) (h : a + 8 ≤ c ∨ c + 8 ≤ a) (ha : a < 2 ^ 32)
    (hc : c < 2 ^ 32) : (m.write64 (F + BitVec.ofNat 64 a) v).read64 (F + BitVec.ofNat 64 c) =
      m.read64 (F + BitVec.ofNat 64 c) :=
  read64_write64_apart_q809l _ _ _ _ (fun i hi => by
    rw [Cx.fadd_q809l]; exact off_of_out F a 8 (c + i) (by omega) (by omega) (by omega))


section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The prologue (`0x1008fe0 .. 0x1009014`), then the block loop. -/
theorem body (X : Cx E F lo out inp n) (key nce : BitVec 64) (ctr : BitVec 32)
    (himg : ∀ b, ImageLoaded (E b))
    (r0 : ∀ b, (E b).regs.read 0#5 = out) (r1 : ∀ b, (E b).regs.read 1#5 = inp)
    (r2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 n) (r3 : ∀ b, (E b).regs.read 3#5 = key)
    (r4 : ∀ b, (E b).regs.read 4#5 = nce)
    (hn : 0 < n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (hct : ∀ b, (E b).mem.read32 nce = ctr)
    (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
    (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
    (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
    (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
    (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a) :
    Reach k E (fun b => mk (E b) (ofState (E b)) 0x1008fe0#64)
      (Fin E F lo out n (fun b => readBytes (E b).mem key 32)
        (fun b => readBytes (E b).mem (nce + 4#64) 12) (fun b => readBytes (E b).mem inp n) ctr) := by
  have hR := X.hR
  have hra := X.ra
  obtain ⟨S, hS⟩ : ∃ S : BitVec 64 → Prop, S = stackBelow lo (F + 160#64) := ⟨_, rfl⟩
  have Fa : F.toNat % 16 = 0 := (align_iff F).mp X.fal
  have Fc : ∀ c, c ≤ 160 → (F + BitVec.ofNat 64 c).toNat = F.toNat + c := fun c h =>
    toNat_add_of_q809l F c (by have := X.fsz; omega)
  have al : ∀ c, c ≤ 160 → c % 16 = 0 → ((F + BitVec.ofNat 64 c) &&& 0b1111#64) = 0#64 := fun c h h' =>
    (align_iff _).mpr (by rw [Fc c h]; omega)
  have spE : ∀ b, (E b).sp.toNat = F.toNat + 160 := fun b => by rw [X.sp b]; exact Fc 160 (by omega)
  have inb : ∀ (a : BitVec 64) (len j : Nat), a.toNat + len ≤ 2 ^ 64 → j < len →
      InBuf (a, len) (a + BitVec.ofNat 64 j) := by
    intro a len j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
    have := a.isLt
    rw [toNat_add_of_q809l a j (by omega)]
    omega
  -- the frame writes
  have W64 : ∀ b (m : Memory) (c : Nat) (v : BitVec 64), Wrote S (E b).mem m → c + 8 ≤ 160 →
      Wrote S (E b).mem (m.write64 (F + BitVec.ofNat 64 c) v) := fun b m c v w h =>
    w.trans_q809l (Wrote.w64_q809l v (fun i hi => by rw [hS, Cx.fadd_q809l]; exact X.stk _ (by omega))
      (w.rwN_q809l (X.frw_q809l (Wrote.refl_q809l _ _) c 8 h)))
  have W2 : ∀ b (m : Memory) (c : Nat) (v1 v2 : BitVec 64), Wrote S (E b).mem m → c + 16 ≤ 160 →
      Wrote S (E b).mem ((m.write64 (F + BitVec.ofNat 64 c) v1).write64 (F + BitVec.ofNat 64 c + 8#64) v2) :=
    fun b m c v1 v2 w h => by
      rw [Cx.fadd_q809l]; exact W64 b _ _ _ (W64 b _ _ _ w (by omega)) (by omega)
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => ((E b).mem.write64 (F + BitVec.ofNat 64 64)
      ((E b).regs.read 29#5)).write64 (F + BitVec.ofNat 64 64 + 8#64) ((E b).regs.read 30#5) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => ((M1 b).write64 (F + BitVec.ofNat 64 80)
      ((E b).regs.read 19#5)).write64 (F + BitVec.ofNat 64 80 + 8#64) ((E b).regs.read 20#5) := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b => ((M2 b).write64 (F + BitVec.ofNat 64 96)
      ((E b).regs.read 21#5)).write64 (F + BitVec.ofNat 64 96 + 8#64) ((E b).regs.read 22#5) := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M : Bool → Memory, M = fun b => ((M3 b).write64 (F + BitVec.ofNat 64 112)
      ((E b).regs.read 23#5)).write64 (F + BitVec.ofNat 64 112 + 8#64) ((E b).regs.read 24#5) := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M : Bool → Memory, M = fun b => ((M4 b).write64 (F + BitVec.ofNat 64 128)
      ((E b).regs.read 25#5)).write64 (F + BitVec.ofNat 64 128 + 8#64) ((E b).regs.read 26#5) := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M : Bool → Memory, M = fun b => ((M5 b).write64 (F + BitVec.ofNat 64 144)
      ((E b).regs.read 27#5)).write64 (F + BitVec.ofNat 64 144 + 8#64) ((E b).regs.read 28#5) := ⟨_, rfl⟩
  have w1 : ∀ b, Wrote S (E b).mem (M1 b) := fun b => by rw [hM1]; exact W2 b _ 64 _ _ (Wrote.refl_q809l _ _) (by omega)
  have w2 : ∀ b, Wrote S (E b).mem (M2 b) := fun b => by rw [hM2]; exact W2 b _ 80 _ _ (w1 b) (by omega)
  have w3 : ∀ b, Wrote S (E b).mem (M3 b) := fun b => by rw [hM3]; exact W2 b _ 96 _ _ (w2 b) (by omega)
  have w4 : ∀ b, Wrote S (E b).mem (M4 b) := fun b => by rw [hM4]; exact W2 b _ 112 _ _ (w3 b) (by omega)
  have w5 : ∀ b, Wrote S (E b).mem (M5 b) := fun b => by rw [hM5]; exact W2 b _ 128 _ _ (w4 b) (by omega)
  have w6 : ∀ b, Wrote S (E b).mem (M6 b) := fun b => by rw [hM6]; exact W2 b _ 144 _ _ (w5 b) (by omega)
  have toAr : ∀ b m, Wrote S (E b).mem m → Wrote (Ar F lo out n) (E b).mem m := fun b m w =>
    w.mono fun a h => Or.inr (hS ▸ h)
  have cd : ∀ b m, Wrote S (E b).mem m → Code m := fun b m w => X.code' (toAr b m w)
  have rw' : ∀ b m (c : Nat), Wrote S (E b).mem m → c + 8 ≤ 160 → RwN m (F + BitVec.ofNat 64 c) 8 :=
    fun b m c w h => X.frw_q809l (toAr b m w) c 8 h
  have rw8 : ∀ b m (c : Nat), Wrote S (E b).mem m → c + 16 ≤ 160 → RwN m (F + BitVec.ofNat 64 c + 8#64) 8 :=
    fun b m c w h => by rw [Cx.fadd_q809l]; exact rw' b m (c + 8) w (by omega)
  -- register reads through the updates
  -- (`rg` below: simp the register file of a chain of updates)
  -- stp x29, x30, [sp, #-96]!
  refine kstpPre hR 0x1008fe0#64 0x1008fe4#64 0x7fe0 29#5 30#5 0xffffffffffffffa0#64 (F + BitVec.ofNat 64 64)
    (fun b => (E b).regs.read 29#5) (fun b => (E b).regs.read 30#5) M1 (by decide +kernel)
    (fun b => X.code b) (hra.at _) rfl rfl (fun b => by show ((E b).sp &&& _) = _; rw [X.sp b]; exact al 160 (by omega) rfl)
    (fun b => by show (E b).sp + _ = _; rw [X.sp b]; bv_omega) (fun b => rfl) (fun b => rfl)
    (fun b => rw' b _ 64 (Wrote.refl_q809l _ _) (by omega)) (fun b => rw8 b _ 64 (Wrote.refl_q809l _ _) (by omega))
    (fun b => by rw [hM1]; rfl) ?_ (fun b _ => by rw [spE b, Fc 64 (by omega)]; omega)
  -- mov x29, sp
  refine kpure_q809l hR _ 0x1008fe4#64 0x1008fe8#64 0x7fe4 _ (by decide +kernel) (fun b => cd b _ (w1 b)) (hra.at _)
    (fun b => ex_movsp _ _ _ 29#5 rfl) ?_
  -- nop
  refine kops hR [.nop] rfl 0x7fe8 0x1008fe8#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide)
    (fun b => cd b _ (w1 b)) (hra.seg _ 1 (by decide) (by decide)) ?_ (fun op h => op_sp_m op)
  simp only [List.foldl, Op.f, List.length_cons, List.length_nil]
  -- adr x5, 0x1000440
  refine kpure_q809l hR _ _ 0x1008ff0#64 0x7fec _ (by decide +kernel) (fun b => cd b _ (w1 b)) (hra.at _)
    (fun b => ex_adr _ _ _ 0xffffffffffff7454#64 5#5 rfl) ?_ (by decide)
  -- stp x19, x20, [sp, #16]
  refine kstpS hR 0x1008ff0#64 0x1008ff4#64 0x7ff0 19#5 20#5 0x10#64 (F + BitVec.ofNat 64 80)
    (fun b => (E b).regs.read 19#5) (fun b => (E b).regs.read 20#5) M2 (by decide +kernel)
    (fun b => cd b _ (w1 b)) (hra.at _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 80 (w1 b) (by omega)) (fun b => rw8 b _ 80 (w1 b) (by omega)) (fun b => by rw [hM2]; rfl) ?_
  -- stp x21, x22, [sp, #32]
  refine kstpS hR 0x1008ff4#64 0x1008ff8#64 0x7ff4 21#5 22#5 0x20#64 (F + BitVec.ofNat 64 96)
    (fun b => (E b).regs.read 21#5) (fun b => (E b).regs.read 22#5) M3 (by decide +kernel)
    (fun b => cd b _ (w2 b)) (hra.at _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 96 (w2 b) (by omega)) (fun b => rw8 b _ 96 (w2 b) (by omega)) (fun b => by rw [hM3]; rfl) ?_
  -- stp x23, x24, [sp, #48]
  refine kstpS hR 0x1008ff8#64 0x1008ffc#64 0x7ff8 23#5 24#5 0x30#64 (F + BitVec.ofNat 64 112)
    (fun b => (E b).regs.read 23#5) (fun b => (E b).regs.read 24#5) M4 (by decide +kernel)
    (fun b => cd b _ (w3 b)) (hra.at _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 112 (w3 b) (by omega)) (fun b => rw8 b _ 112 (w3 b) (by omega)) (fun b => by rw [hM4]; rfl) ?_
  -- stp x25, x26, [sp, #64]
  refine kstpS hR 0x1008ffc#64 0x1009000#64 0x7ffc 25#5 26#5 0x40#64 (F + BitVec.ofNat 64 128)
    (fun b => (E b).regs.read 25#5) (fun b => (E b).regs.read 26#5) M5 (by decide +kernel)
    (fun b => cd b _ (w4 b)) (hra.at _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 128 (w4 b) (by omega)) (fun b => rw8 b _ 128 (w4 b) (by omega)) (fun b => by rw [hM5]; rfl) ?_
  -- stp x27, x28, [sp, #80]
  refine kstpS hR 0x1009000#64 0x1009004#64 0x8000 27#5 28#5 0x50#64 (F + BitVec.ofNat 64 144)
    (fun b => (E b).regs.read 27#5) (fun b => (E b).regs.read 28#5) M6 (by decide +kernel)
    (fun b => cd b _ (w5 b)) (hra.at _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 144 (w5 b) (by omega)) (fun b => rw8 b _ 144 (w5 b) (by omega)) (fun b => by rw [hM6]; rfl) ?_
  -- sub sp, sp, #0x40
  refine kpure_q809l hR _ 0x1009004#64 0x1009008#64 0x8004 _ (by decide +kernel) (fun b => cd b _ (w6 b)) (hra.at _)
    (fun b => ex_subsp _ _ _ 0x040#12) ?_ (hspf := fun b _ => by
      show (F + BitVec.ofNat 64 64 - (0x040#12).zeroExtend 64).toNat ≤ _
      rw [show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, BitVec.add_sub_cancel, spE b]
      omega)
  have RD : ∀ b (a : BitVec 64) (c : Nat), (∀ j, j < c + 8 → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (M6 b).canRead (a + BitVec.ofNat 64 c) 8 = true ∧
      (M6 b).read64 (a + BitVec.ofNat 64 c) = (E b).mem.read64 (a + BitVec.ofNat 64 c) := fun b a c h =>
    ⟨canRead_of 8 _ (fun i hi => by
      rw [Cx.fadd_q809l]; exact readable_congr ((w6 b).perm _) ((w6 b).vm _) (h (c + i) (by omega)).1),
     read64_congr_q809l (P := fun a => ¬ S a) (fun a ha => (w6 b).rd a ha) _
      (fun i hi => by rw [Cx.fadd_q809l]; exact (h (c + i) (by omega)).2)⟩
  have Rk : ∀ b j, j < 32 → IsReadable (E b).mem (key + BitVec.ofNat 64 j) ∧ ¬ S (key + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨krd b _ (inb key 32 j kb hj), by rw [hS]; exact kns _ (inb key 32 j kb hj)⟩
  have Rn : ∀ b j, j < 16 → IsReadable (E b).mem (nce + BitVec.ofNat 64 j) ∧ ¬ S (nce + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨nrd b _ (inb nce 16 j nb hj), by rw [hS]; exact nns _ (inb nce 16 j nb hj)⟩
  have Rc : ∀ b j, j < 16 → IsReadable (E b).mem (0x1000440#64 + BitVec.ofNat 64 j) ∧
      ¬ S (0x1000440#64 + BitVec.ofNat 64 j) := fun b j hj => by
    obtain ⟨-, hp, hm⟩ := rod (E b) (himg b) j hj
    refine ⟨⟨⟨_, hp, rod_perm.2⟩, hm⟩, fun hs => ?_⟩
    have := (X.srw b _ (hS ▸ hs)).1
    rw [hp] at this
    exact rod_perm.1 (Option.some.inj this)
  -- ldp x22, x23, [x5]
  refine kldpX hR 0x1009008#64 0x100900c#64 0x8008 22#5 23#5 5#5 0#64 (0x1000440#64 + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 8)) (by decide +kernel)
    (fun b => cd b _ (w6 b)) (hra.at _) rfl rfl rfl (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> decide)
    (fun b => (RD b _ 0 (fun j hj => Rc b j (by omega))).1)
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact (RD b _ 8 (fun j hj => Rc b j (by omega))).1)
    (fun b => (RD b _ 0 (fun j hj => Rc b j (by omega))).2)
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact (RD b _ 8 (fun j hj => Rc b j (by omega))).2) ?_
  -- ldp x24, x25, [x3]
  refine kldpX hR 0x100900c#64 0x1009010#64 0x800c 24#5 25#5 3#5 0#64 (key + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 8)) (by decide +kernel)
    (fun b => cd b _ (w6 b)) (hra.at _) rfl rfl rfl (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; exact congrArg (· + _) (r3 b))
    (fun b => (RD b _ 0 (fun j hj => Rk b j (by omega))).1)
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact (RD b _ 8 (fun j hj => Rk b j (by omega))).1)
    (fun b => (RD b _ 0 (fun j hj => Rk b j (by omega))).2)
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact (RD b _ 8 (fun j hj => Rk b j (by omega))).2) ?_
  -- ldp x26, x27, [x3, #16]
  refine kldpX hR 0x1009010#64 0x1009014#64 0x8010 26#5 27#5 3#5 0x10#64 (key + BitVec.ofNat 64 16)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 16))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 24)) (by decide +kernel)
    (fun b => cd b _ (w6 b)) (hra.at _) rfl rfl rfl (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; exact congrArg (· + _) (r3 b))
    (fun b => (RD b _ 16 (fun j hj => Rk b j (by omega))).1)
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact (RD b _ 24 (fun j hj => Rk b j (by omega))).1)
    (fun b => (RD b _ 16 (fun j hj => Rk b j (by omega))).2)
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact (RD b _ 24 (fun j hj => Rk b j (by omega))).2) ?_
  -- ldp x28, x30, [x4]
  refine kldpX hR 0x1009014#64 0x1009018#64 0x8014 28#5 30#5 4#5 0#64 (nce + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 8)) (by decide +kernel)
    (fun b => cd b _ (w6 b)) (hra.at _) rfl rfl rfl (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; exact congrArg (· + _) (r4 b))
    (fun b => (RD b _ 0 (fun j hj => Rn b j (by omega))).1)
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact (RD b _ 8 (fun j hj => Rn b j (by omega))).1)
    (fun b => (RD b _ 0 (fun j hj => Rn b j (by omega))).2)
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact (RD b _ 8 (fun j hj => Rn b j (by omega))).2) ?_
  refine loop_q809l X _ _ _ ctr 0 _ (fun b => ?_)
  have sv : ∀ q, q < 12 → (M6 b).read64 (F + BitVec.ofNat 64 (64 + 8 * q)) = sav (E b) q := by
    intro q hq
    simp only [hM6, hM5, hM4, hM3, hM2, hM1, Cx.fadd_q809l]
    obtain _|_|_|_|_|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | simp (disch := omega) only [fr, read64_write64_same_q809l, Nat.reduceAdd, Nat.reduceMul]
        simp [sav]
  have e0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 (64 * 0) = x := fun x => by simp
  have rdN : ∀ i, i < 3 → leWord (readBytes (E b).mem (nce + 4#64) 12) i
      = (E b).mem.read32 (nce + BitVec.ofNat 64 (4 + 4 * i)) := fun i hi => by
    rw [leWord_rb _ _ _ _ (by omega), Cx.fadd_q809l]
  refine ⟨⟨⟨by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl, ?_, sv, by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl, fun _ _ _ => rfl, toAr b _ (w6 b)⟩,
    by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; rw [e0]; exact r0 b, by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; rw [e0]; exact r1 b, by omega, len_rb _ _ _, nw,
    by simp [readBytes], ?_⟩, by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]; exact r2 b, fun q hq => ?_⟩
  · show F + BitVec.ofNat 64 64 - (0x040#12).zeroExtend 64 = F
    rw [show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, BitVec.add_sub_cancel]
  · simp only [Nat.mul_zero, Nat.sub_zero, List.drop_zero, BitVec.add_zero]
    show readBytes (M6 b) inp n = _
    unfold readBytes
    refine List.map_congr_left fun j hj => (w6 b).rd _ ?_
    rw [hS]; exact X.nsi _ (inb inp n j X.inn (List.mem_range.mp hj))
  · rw [initState_eq]
    obtain _|_|_|_|_|_|_|_|q := q
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 16 0 (by omega), rod_rb _ (himg b), sig_w.1, sig_w.2.1]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 16 1 (by omega), rod_rb _ (himg b), sig_w.2.2.1, sig_w.2.2.2]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 32 0 (by omega)]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 32 1 (by omega)]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 2)) = _
      rw [pkw _ _ 32 2 (by omega)]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 3)) = _
      rw [pkw _ _ 32 3 (by omega)]; rfl
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 0) = pk (ctr + BitVec.ofNat 32 0)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 0)
      rw [read64_pk, Cx.fadd_q809l 0 4 nce, rdN 0 (by omega), BitVec.add_zero, BitVec.add_zero, hct b]
    · simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 8) = pk (leWord (readBytes (E b).mem (nce + 4#64) 12) 1)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 2)
      rw [read64_pk, Cx.fadd_q809l 8 4 nce, rdN 1 (by omega), rdN 2 (by omega)]
    · omega

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohw
/-!
# q783: `ChaCha20_ctr32_nohw` (`0x1008fe0`), the `ctr32Nohw` field of `ChachaOk`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

theorem reach_mono {s₀ S : Bool → State} {Q Q' : (Bool → State) → Prop} (h : Reach k s₀ S Q)
    (hq : ∀ T, Q T → Q' T) : Reach k s₀ S Q' := fun hs => by
  obtain ⟨tr, S', a, c, d⟩ := h hs
  exact ⟨tr, S', a, c, hq _ d⟩

theorem returnSites_nohw : returnSites ctr32NohwAddr = [0x1004cb4#64, 0x1004cdc#64] := by
  decide +kernel

end Q783.ChN

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN in
theorem Q783.ctr32NohwOk (k : State → State) :
    PlainCall (kernelProgram k) ctr32NohwAddr ctrShape
      (fun p s => 0 < p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
        readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
        SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
      (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
      (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
        readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hsp1, hra1, ⟨hpre1, hn, nw, hle1, sod⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, -, -, hle2, -⟩⟩ := h2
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
  have hpc : ∀ b, (E b).pc = 0x1008fe0#64 :=
    @both (fun s => s.pc = 0x1008fe0#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (ctrShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (ctrShape p) s) hpre1 hpre2
  have hle : ∀ b, readLe (E b).mem p.arg.nonce 4 = p.arg.ctr.toNat :=
    @both (fun s => readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat) hle1 hle2
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = s1.regs.read 30 :=
    @both (fun s => s.regs.read 30 = s1.regs.read 30) rfl h30
  have hR : Run E E := ⟨hrun, hdit⟩
  have raO : RaOut E := by
    intro pc a c b e
    rw [hra b] at e
    rw [returnSites_nohw] at hra1
    rcases List.mem_cons.mp hra1 with h | h
    · rw [e, h] at a
      exact absurd a (by decide)
    · rw [e, List.mem_singleton.mp h] at a
      exact absurd a (by decide)
  -- the entry facts
  have xr : ∀ b (i : Nat) (h : i < 5),
      (E b).regs.read (BitVec.ofNat 5 i) = (ctrShape p).args[i]'(by simp [ctrShape]; omega) :=
    fun b i h => (pre b).1.1 i _ (by omega)
  have bnd : ∀ x ∈ (ctrShape p).ins ++ (ctrShape p).outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    exact h
  have mi : (p.arg.inp, p.arg.n) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mk' : (p.arg.key, 32) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mn : (p.arg.nonce, 16) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mo : (p.arg.out, p.arg.n) ∈ (ctrShape p).outs := by simp [ctrShape]
  have bi := bnd _ (List.mem_append_left _ mi)
  have bk := (bnd _ (List.mem_append_left _ mk')).2
  have bn := (bnd _ (List.mem_append_left _ mn)).2
  have bo := bnd _ (List.mem_append_right _ mo)
  have hrd : ∀ b, ∀ x ∈ (ctrShape p).ins, ∀ a, InBuf x a → IsReadable (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hrwo : ∀ b a, InBuf (p.arg.out, p.arg.n) a → IsRw (E b).mem a := fun b a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h _ mo a ha
  have hnstk : ∀ x ∈ (ctrShape p).ins ++ (ctrShape p).outs, ∀ a, InBuf x a → ¬ stackBelow p.stackLo SP a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hneed : p.stackLo.toNat + 1024 ≤ SP.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hstk : ∀ b a, stackBelow p.stackLo SP a → IsRw (E b).mem a ∧ ¬ InImage a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
    have h2 := h.2.2; rw [hsp] at h2; exact h2
  -- the frame
  obtain ⟨F, hF⟩ : ∃ F, F = SP - 160#64 := ⟨_, rfl⟩
  have Fn : F.toNat = SP.toNat - 160 := by
    rw [hF, BitVec.toNat_sub, show (160#64).toNat = 160 from rfl]
    have := SP.isLt
    omega
  have FS : F + 160#64 = SP := by rw [hF]; exact BitVec.sub_add_cancel _ _
  have X : Cx E F p.stackLo p.arg.out p.arg.inp p.arg.n := by
    refine ⟨hR, raO, fun b => (hra b).trans (hra false).symm, fun b => by rw [FS]; exact hsp b,
      al16 F (by rw [Fn]; rw [hSPd] at *; omega), by have := SP.isLt; omega,
      fun c hc => ?_, fun b a h => (hstk b a (by rw [← FS]; exact h)).1,
      fun b => code_of_loaded_q809l (hiE b), bo.2, bi.2, bo.1, hrwo,
      fun b a h => hrd b _ mi a h, fun a h => by rw [FS]; exact hnstk _ (List.mem_append_right _ mo) a h,
      fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mi) a h, sod⟩
    unfold stackBelow
    rw [FS, toNat_add_of_q809l F c (by have := SP.isLt; omega), Fn]
    omega
  have goalR : Reach k E E (fun T => ∀ b, Ret (Q772.Poly.Foot (ctrShape p) p.stackLo (E b).sp) (E b) (T b) ∧
      (BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
        readBytes (T b).mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) (E b))) := by
    have start : (fun b => mk (E b) (ofState (E b)) 0x1008fe0#64) = E := by
      funext b; rw [← hpc b]; exact mk_ofState _
    have B := body (k := k) X p.arg.key p.arg.nonce p.arg.ctr hiE (fun b => xr b 0 (by omega))
      (fun b => xr b 1 (by omega)) (fun b => xr b 2 (by omega)) (fun b => xr b 3 (by omega))
      (fun b => xr b 4 (by omega)) hn nw
      (fun b => by
        apply BitVec.eq_of_toNat_eq
        rw [← readLe4, hle b])
      bk bn (fun b a h => hrd b _ mk' a h) (fun b a h => hrd b _ mn a h)
      (fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mk') a h)
      (fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mn) a h)
    rw [start] at B
    refine reach_mono B fun T hT b => ⟨?_, fun _ _ => (hT b).2⟩
    have R := (hT b).1
    refine ⟨R.pc, R.regs, R.sp, R.vregs, R.status, R.tp, R.fpsr, R.dit, R.excl, R.os,
      R.mem.mono fun a h => ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨_, mo, h⟩
    · right; rw [hsp b, ← FS]; exact h
  exact (by rw [← E1, ← E2]; exact leaf_finish (extra := fun b s =>
    BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) (E b)) hlowE hiE hrun pre goalR)
end

section
-- module Solutions.Q809L.Q783.ChWrapMain
/-!
# q783: `CRYPTO_chacha_20` from `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem chacha20Ok_of (k : State → State)
    (hN : PlainCall (kernelProgram k) ctr32NohwAddr ctrShape
      (fun p s => 0 < p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
        readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
        SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
      (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
      (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
        readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀))
    (hV : PlainCall (kernelProgram k) ctr32NeonAddr ctrShape
      (fun p s => 192 ≤ p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
        readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
        SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
      (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
      (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
        readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀)) :
    PlainCall (kernelProgram k) chacha20Addr chShape
      (fun p s => (s.regs.read 5).setWidth 32 = p.arg.ctr ∧
        SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
      (fun p s₀ => plainSecOut p.sec p.stackLo (chShape p) (fun _ => False) s₀)
      (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 12) →
        readBytes s.mem p.arg.out p.arg.n = chOut p.arg p.arg.nonce s₀) := by
  refine Q794.plainCall_of_runsE k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ he1 he2 h1 h2 hlow
  obtain ⟨hdit1, hal1, hra1, hpre1, hctr1, hsod⟩ := h1
  obtain ⟨hdit2, -, -, hpre2, hctr2, -⟩ := h2
  obtain ⟨E, hEd⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hEd]; rfl
  have E2 : E true = s2 := by rw [hEd]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hlow' := hlow
  obtain ⟨lreg, -, -, -, -, -, -, lsp, lpc, -, -, -, -, lst, -⟩ := hlow
  have h30 : ¬ p.sec.regs 30 := hpre1.2.2.2.2.2.1
  have hE : Ctx p s1.sp E (s1.regs.read 30) :=
    ⟨both (P := fun s => s.status = .Running) hrun1 (lst ▸ hrun1),
      both (P := fun s => s.dit = true) hdit1 hdit2, both (P := ImageLoaded) hi1 hi2,
      both (P := fun s => s.pc = chacha20Addr) hpc1 (lpc ▸ hpc1),
      both (P := fun s => s.sp = s1.sp) rfl lsp.symm,
      both (P := fun s => s.regs.read 30 = s1.regs.read 30) rfl (lreg 30 h30).symm, hra1,
      both (P := PlainPre p.sec p.stackLo (chShape p)) hpre1 hpre2,
      both (P := fun s => (s.regs.read 5).setWidth 32 = p.arg.ctr) hctr1 hctr2, hsod,
      by rw [E1, E2]; exact hlow', hal1, both (P := EnvOk) he1 he2⟩
  obtain ⟨tr, T, hr, heq, himg, hl, hpost⟩ := pro_ok_q809l hN hV hE (fun _ => Nat.le_refl _)
  have r1 := hr false
  have r2 := hr true
  have q1 := hpost false
  have q2 := hpost true
  rw [E1] at r1 q1 hl
  rw [E2] at r2 q2
  exact ⟨T false, T true, tr false, tr true, r1, r2, heq, himg false, himg true, (), hl,
    ⟨q1.1, q1.2.1, q1.2.2⟩, ⟨q2.1, q2.2.1, q2.2.2⟩⟩

end Q783
end

section
-- module Solutions.Q809L.Q794N.Vec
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

/-! ## Lane extraction from the semantics' masks and shifts -/

/-! ## The lane-wise operations -/

/-! ## `execInstPure` in lane form -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.VMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `ld1`/`st1` (multiple structures, `.4s`/`.16b`, 128-bit registers) on the `Vw` view
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem loadRegs_mk (m : Memory) (k : Nat) : ∀ (vt : BitVec 5) (ea : BitVec 64) (E : State) (V : Vw)
    (pc : BitVec 64), simdLoadRegs .Q128 m k vt ea (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, ldv m k vt ea V.v⟩ pc := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro vt ea E V pc
    show simdLoadRegs .Q128 m k (vt + 1#5) (ea + BitVec.ofNat 64 16) ((mk E V pc).writeVReg128 vt (m.read128 ea)) = _
    exact ih (vt + 1#5) (ea + BitVec.ofNat 64 16) E ⟨V.r, V.sp, V.ps, V.m, vupd V.v vt (m.read128 ea)⟩ pc

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k`. -/
theorem kld1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Ret2
/-!
# q794n: returns that keep only the low halves of `v8..v15`

The 512-byte path restores `d8..d15` with `ldp d`, which zero-extends: the high halves of `v8..v15`
come back zero. `AbiReturn` and `LowEq` (with `vhi` secret after the call) only look at the low
64 bits, so `Ret'` asks for those only, and `leaf_finish'` is `leaf_finish` for `Ret'`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000

namespace Q794N

theorem _root_.Q772.Poly.Ret.ret' {A : BitVec 64 → Prop} {E T : State} (R : Ret A E T) : Ret' A E T :=
  ⟨R.pc, R.regs, R.sp, fun i h h' => by rw [R.vregs i h h'], R.status, R.tp, R.fpsr, R.dit, R.excl,
    R.os, R.mem⟩

theorem leaf_finish' {k : State → State} {E : Bool → State} {sec : Secrets} {stackLo : BitVec 64}
    {sh : PlainShape} {extra : Bool → State → Prop}
    (hlow : LowEq sec (E false) (E true))
    (himg : ∀ b, ImageLoaded (E b)) (hrun : ∀ b, (E b).status = .Running)
    (hpre : ∀ b, PlainPre sec stackLo sh (E b))
    (hr : Reach k E E (fun T => ∀ b, Ret' (Foot sh stackLo (E b).sp) (E b) (T b) ∧ extra b (T b))) :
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
        fun i h h' => (hf b).vregs i h h'⟩,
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
    rw [(hf false).vregs i h8.1 h8.2, (hf true).vregs i h8.1 h8.2]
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

theorem _root_.Q783.ChN.Fin.fin' {E : Bool → State} {F lo out : BitVec 64} {n : Nat} {key nonce P : Bool → List (BitVec 8)}
    {ctr : BitVec 32} {T : Bool → State} (h : Fin E F lo out n key nonce P ctr T) :
    Fin' E F lo out n key nonce P ctr T := fun b => ⟨(h b).1.ret', (h b).2⟩

theorem reach_mono' {k : State → State} {s₀ S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h : Reach k s₀ S Q) (hq : ∀ T, Q T → Q' T) : Reach k s₀ S Q' := fun hs => by
  obtain ⟨tr, S', a, c, d⟩ := h hs
  exact ⟨tr, S', a, c, hq _ d⟩

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Pro
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the prologue of `ChaCha20_ctr32_neon` (`0x1009360 .. 0x1009388`) and the branch on
`n ≥ 512`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem proN (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64)
    (r0 : ∀ b, (E b).regs.read 0#5 = out) (r1 : ∀ b, (E b).regs.read 1#5 = inp)
    (r2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 n) (r3 : ∀ b, (E b).regs.read 3#5 = key)
    (r4 : ∀ b, (E b).regs.read 4#5 = nce)
    (h256 : ∀ V : Bool → Vw, (∀ b, PS (E b) F lo out inp n key nce (V b)) → n < 512 →
      Reach k E (fun b => mk (E b) (V b) 0x100938c#64) Q)
    (h512 : ∀ V : Bool → Vw, (∀ b, PS (E b) F lo out inp n key nce (V b)) → 512 ≤ n →
      Reach k E (fun b => mk (E b) (V b) 0x1009a44#64) Q) :
    Reach k E (fun b => mk (E b) (ofState (E b)) 0x1009360#64) Q := by
  have hR := X.hR
  obtain ⟨S, hS⟩ : ∃ S : BitVec 64 → Prop, S = stackBelow lo (F + 160#64) := ⟨_, rfl⟩
  have Fa : F.toNat % 16 = 0 := (align_iff F).mp X.fal
  have Fc : ∀ c, c ≤ 160 → (F + BitVec.ofNat 64 c).toNat = F.toNat + c := fun c h =>
    toNat_add_of_q809l F c (by have := X.fsz; omega)
  have al : ∀ c, c ≤ 160 → c % 16 = 0 → ((F + BitVec.ofNat 64 c) &&& 0b1111#64) = 0#64 := fun c h h' =>
    (align_iff _).mpr (by rw [Fc c h]; omega)
  have spE : ∀ b, (E b).sp.toNat = F.toNat + 160 := fun b => by rw [X.sp b]; exact Fc 160 (by omega)
  have W64 : ∀ b (m : Memory) (c : Nat) (v : BitVec 64), Wrote S (E b).mem m → c + 8 ≤ 160 →
      Wrote S (E b).mem (m.write64 (F + BitVec.ofNat 64 c) v) := fun b m c v w h =>
    w.trans_q809l (Wrote.w64_q809l v (fun i hi => by rw [hS, Cx.fadd_q809l]; exact X.stk _ (by omega))
      (w.rwN_q809l (X.frw_q809l (Wrote.refl_q809l _ _) c 8 h)))
  have W2 : ∀ b (m : Memory) (c : Nat) (v1 v2 : BitVec 64), Wrote S (E b).mem m → c + 16 ≤ 160 →
      Wrote S (E b).mem ((m.write64 (F + BitVec.ofNat 64 c) v1).write64 (F + BitVec.ofNat 64 c + 8#64) v2) :=
    fun b m c v1 v2 w h => by
      rw [Cx.fadd_q809l]; exact W64 b _ _ _ (W64 b _ _ _ w (by omega)) (by omega)
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => ((E b).mem.write64 (F + BitVec.ofNat 64 64)
      ((E b).regs.read 29#5)).write64 (F + BitVec.ofNat 64 64 + 8#64) ((E b).regs.read 30#5) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => ((M1 b).write64 (F + BitVec.ofNat 64 80)
      ((E b).regs.read 19#5)).write64 (F + BitVec.ofNat 64 80 + 8#64) ((E b).regs.read 20#5) := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b => ((M2 b).write64 (F + BitVec.ofNat 64 96)
      ((E b).regs.read 21#5)).write64 (F + BitVec.ofNat 64 96 + 8#64) ((E b).regs.read 22#5) := ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M : Bool → Memory, M = fun b => ((M3 b).write64 (F + BitVec.ofNat 64 112)
      ((E b).regs.read 23#5)).write64 (F + BitVec.ofNat 64 112 + 8#64) ((E b).regs.read 24#5) := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M : Bool → Memory, M = fun b => ((M4 b).write64 (F + BitVec.ofNat 64 128)
      ((E b).regs.read 25#5)).write64 (F + BitVec.ofNat 64 128 + 8#64) ((E b).regs.read 26#5) := ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M : Bool → Memory, M = fun b => ((M5 b).write64 (F + BitVec.ofNat 64 144)
      ((E b).regs.read 27#5)).write64 (F + BitVec.ofNat 64 144 + 8#64) ((E b).regs.read 28#5) := ⟨_, rfl⟩
  have w1 : ∀ b, Wrote S (E b).mem (M1 b) := fun b => by rw [hM1]; exact W2 b _ 64 _ _ (Wrote.refl_q809l _ _) (by omega)
  have w2 : ∀ b, Wrote S (E b).mem (M2 b) := fun b => by rw [hM2]; exact W2 b _ 80 _ _ (w1 b) (by omega)
  have w3 : ∀ b, Wrote S (E b).mem (M3 b) := fun b => by rw [hM3]; exact W2 b _ 96 _ _ (w2 b) (by omega)
  have w4 : ∀ b, Wrote S (E b).mem (M4 b) := fun b => by rw [hM4]; exact W2 b _ 112 _ _ (w3 b) (by omega)
  have w5 : ∀ b, Wrote S (E b).mem (M5 b) := fun b => by rw [hM5]; exact W2 b _ 128 _ _ (w4 b) (by omega)
  have w6 : ∀ b, Wrote S (E b).mem (M6 b) := fun b => by rw [hM6]; exact W2 b _ 144 _ _ (w5 b) (by omega)
  have toAr : ∀ b m, Wrote S (E b).mem m → Wrote (Ar F lo out n) (E b).mem m := fun b m w =>
    w.mono fun a h => Or.inr (hS ▸ h)
  have cd : ∀ b m, Wrote S (E b).mem m → Code m := fun b m w => X.code' (toAr b m w)
  have rw' : ∀ b m (c : Nat), Wrote S (E b).mem m → c + 8 ≤ 160 → RwN m (F + BitVec.ofNat 64 c) 8 :=
    fun b m c w h => X.frw_q809l (toAr b m w) c 8 h
  have rw8 : ∀ b m (c : Nat), Wrote S (E b).mem m → c + 16 ≤ 160 → RwN m (F + BitVec.ofNat 64 c + 8#64) 8 :=
    fun b m c w h => by rw [Cx.fadd_q809l]; exact rw' b m (c + 8) w (by omega)
  -- stp x29, x30, [sp, #-96]!
  refine kstpPre hR 0x1009360#64 0x1009364#64 0x8360 29#5 30#5 0xffffffffffffffa0#64 (F + BitVec.ofNat 64 64)
    (fun b => (E b).regs.read 29#5) (fun b => (E b).regs.read 30#5) M1 (by decide +kernel)
    (fun b => X.code b) (raN.at_q809l _) rfl rfl (fun b => by show ((E b).sp &&& _) = _; rw [X.sp b]; exact al 160 (by omega) rfl)
    (fun b => by show (E b).sp + _ = _; rw [X.sp b]; bv_omega) (fun b => rfl) (fun b => rfl)
    (fun b => rw' b _ 64 (Wrote.refl_q809l _ _) (by omega)) (fun b => rw8 b _ 64 (Wrote.refl_q809l _ _) (by omega))
    (fun b => by rw [hM1]; rfl) ?_ (fun b _ => by rw [spE b, Fc 64 (by omega)]; omega)
  -- mov x29, sp
  refine kpure_q809l hR _ 0x1009364#64 0x1009368#64 0x8364 _ (by decide +kernel) (fun b => cd b _ (w1 b)) (raN.at_q809l _)
    (fun b => ex_movsp _ _ _ 29#5 rfl) ?_
  -- nop
  refine kops hR [.nop] rfl 0x8368 0x1009368#64 (dec_ops _ _ (by decide +kernel)) (by decide) (by decide) (by decide)
    (fun b => cd b _ (w1 b)) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op h => op_sp_m op)
  simp only [List.foldl, Op.f, List.length_cons, List.length_nil]
  -- adr x5, 0x1000440
  refine kpure_q809l hR _ _ 0x1009370#64 0x836c _ (by decide +kernel) (fun b => cd b _ (w1 b)) (raN.at_q809l _)
    (fun b => ex_adr _ _ _ 0xffffffffffff70d4#64 5#5 rfl) ?_ (by decide)
  -- stp x19, x20, [sp, #16]
  refine kstpS hR 0x1009370#64 0x1009374#64 0x8370 19#5 20#5 0x10#64 (F + BitVec.ofNat 64 80)
    (fun b => (E b).regs.read 19#5) (fun b => (E b).regs.read 20#5) M2 (by decide +kernel)
    (fun b => cd b _ (w1 b)) (raN.at_q809l _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 80 (w1 b) (by omega)) (fun b => rw8 b _ 80 (w1 b) (by omega)) (fun b => by rw [hM2]; rfl) ?_
  -- stp x21, x22, [sp, #32]
  refine kstpS hR 0x1009374#64 0x1009378#64 0x8374 21#5 22#5 0x20#64 (F + BitVec.ofNat 64 96)
    (fun b => (E b).regs.read 21#5) (fun b => (E b).regs.read 22#5) M3 (by decide +kernel)
    (fun b => cd b _ (w2 b)) (raN.at_q809l _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 96 (w2 b) (by omega)) (fun b => rw8 b _ 96 (w2 b) (by omega)) (fun b => by rw [hM3]; rfl) ?_
  -- stp x23, x24, [sp, #48]
  refine kstpS hR 0x1009378#64 0x100937c#64 0x8378 23#5 24#5 0x30#64 (F + BitVec.ofNat 64 112)
    (fun b => (E b).regs.read 23#5) (fun b => (E b).regs.read 24#5) M4 (by decide +kernel)
    (fun b => cd b _ (w3 b)) (raN.at_q809l _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 112 (w3 b) (by omega)) (fun b => rw8 b _ 112 (w3 b) (by omega)) (fun b => by rw [hM4]; rfl) ?_
  -- stp x25, x26, [sp, #64]
  refine kstpS hR 0x100937c#64 0x1009380#64 0x837c 25#5 26#5 0x40#64 (F + BitVec.ofNat 64 128)
    (fun b => (E b).regs.read 25#5) (fun b => (E b).regs.read 26#5) M5 (by decide +kernel)
    (fun b => cd b _ (w4 b)) (raN.at_q809l _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 128 (w4 b) (by omega)) (fun b => rw8 b _ 128 (w4 b) (by omega)) (fun b => by rw [hM5]; rfl) ?_
  -- stp x27, x28, [sp, #80]
  refine kstpS hR 0x1009380#64 0x1009384#64 0x8380 27#5 28#5 0x50#64 (F + BitVec.ofNat 64 144)
    (fun b => (E b).regs.read 27#5) (fun b => (E b).regs.read 28#5) M6 (by decide +kernel)
    (fun b => cd b _ (w5 b)) (raN.at_q809l _) rfl rfl (fun b => al 64 (by omega) rfl)
    (fun b => by show F + BitVec.ofNat 64 64 + _ = _; rw [Cx.fadd_q809l]) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl) (fun b => by simp (config := { decide := true }) only [setR_r, setSp_r, setM_r, Poly.set, if_true, if_false] <;> rfl)
    (fun b => rw' b _ 144 (w5 b) (by omega)) (fun b => rw8 b _ 144 (w5 b) (by omega)) (fun b => by rw [hM6]; rfl) ?_
  suffices H : ∀ W : Bool → Vw, (∀ b, PS (E b) F lo out inp n key nce (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x1009384#64) Q by
    refine H _ (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => rfl, fun q hq => ?_, hS ▸ w6 b⟩)
    all_goals first
      | (simp (config := { decide := true }) only [setPs, setR, setM, setSp, ofState, if_true, if_false]; done)
      | (show (E b).regs.read 0#5 = _; exact r0 b)
      | (show (E b).regs.read 1#5 = _; exact r1 b)
      | (show (E b).regs.read 2#5 = _; exact r2 b)
      | (show (E b).regs.read 3#5 = _; exact r3 b)
      | (show (E b).regs.read 4#5 = _; exact r4 b)
      | (show (M6 b).read64 _ = _
         simp only [hM6, hM5, hM4, hM3, hM2, hM1, Cx.fadd_q809l]
         obtain _|_|_|_|_|_|_|_|_|_|_|_|q := q
         all_goals first
           | omega
           | simp (disch := omega) only [fr, read64_write64_same_q809l, Nat.reduceAdd, Nat.reduceMul]
             simp [sav])
      | (show (E b).regs.read 31#5 = _; rfl)
      | (show (0x1009368#64 + BitVec.ofNat 64 (4 * (0 + 1)) + 0xffffffffffff70d4#64 : BitVec 64) = _; rfl)
  intro W hW
  have cW : ∀ b, Code (W b).m := fun b => cd b _ (hS ▸ (hW b).w)
  -- cmp x2, #0x200
  refine kpure_q809l hR (fun b => setPs (W b) (cmpf (BitVec.ofNat 64 n) ((0x200#12).zeroExtend 64))) 0x1009384#64
    0x1009388#64 0x8384 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x200#12 false) (by decide +kernel) cW (raN.at_q809l _)
    (fun b => by rw [ex_cmpi_q809l _ _ _ 2#5 0x200#12 rfl, (hW b).x2]; rfl) ?_
  have hW' : ∀ b, PS (E b) F lo out inp n key nce (setPs (W b) (cmpf (BitVec.ofNat 64 n) ((0x200#12).zeroExtend 64))) :=
    fun b => let h := hW b; ⟨h.x0, h.x1, h.x2, h.x3, h.x4, h.x5, h.x29, h.sp, h.r31, h.v, h.sv, h.w⟩
  have pc2 : (cmpf (BitVec.ofNat 64 n) ((0x200#12).zeroExtend 64)).c = decide (512 ≤ n) := by
    rw [cmpf_c_q809l]
    have := X.hn
    simp only [BitVec.toNat_ofNat, show ((0x200#12).zeroExtend 64).toNat = 512 from rfl]
    rw [Nat.mod_eq_of_lt this]
  -- b.cs
  by_cases hn : 512 ≤ n
  · refine kpure_q809l hR _ _ 0x1009a44#64 0x8388 _ (by decide +kernel) cW (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x6bc#64 _ .CS true (by
        show (cmpf (BitVec.ofNat 64 n) ((0x200#12).zeroExtend 64)).c = true
        rw [pc2]; simp [hn]) rfl) ?_
    exact h512 _ hW' hn
  · refine kpure_q809l hR _ _ 0x100938c#64 0x8388 _ (by decide +kernel) cW (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0x6bc#64 _ .CS false (by
        show (cmpf (BitVec.ofNat 64 n) ((0x200#12).zeroExtend 64)).c = false
        rw [pc2]; simp [hn]) rfl) ?_
    exact h256 _ hW' (by omega)

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Setup
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte path's setup (`0x100938c .. 0x10093bc`), into the loop head `0x10093c0`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- `ld1 {vt..}, [xn]` (no write-back; any `Rm` field). -/
theorem kld1n {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt rm : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) false rm vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨(V b).r, (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

theorem rd128_P4 (m : Memory) (a : BitVec 64) : m.read128 a =
    P4 (m.read32 a) (m.read32 (a + 4#64)) (m.read32 (a + 8#64)) (m.read32 (a + 8#64 + 4#64)) := by
  apply BitVec.eq_of_toNat_eq
  unfold Mem.read128
  rw [toNat_append', read64_pk m (a + 8#64), read64_pk m a, toNat_pk, toNat_pk, toNat_P4]
  omega

/-- A 16-byte load from a byte buffer as four little-endian words. -/
theorem rd128_lw (m : Memory) (a : BitVec 64) (len c : Nat) (h : c + 16 ≤ len) (hc : c % 4 = 0) :
    m.read128 (a + BitVec.ofNat 64 c) = P4 (leWord (readBytes m a len) (c / 4))
      (leWord (readBytes m a len) (c / 4 + 1)) (leWord (readBytes m a len) (c / 4 + 2))
      (leWord (readBytes m a len) (c / 4 + 3)) := by
  rw [rd128_P4, leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega),
    leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega)]
  have g : ∀ x y : Nat, x = y → m.read32 (a + BitVec.ofNat 64 x) = m.read32 (a + BitVec.ofNat 64 y) :=
    fun x y h => by rw [h]
  simp only [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    Cx.fadd_q809l]
  rw [g c (4 * (c / 4)) (by omega), g (c + 4) (4 * (c / 4 + 1)) (by omega), g (c + 8) (4 * (c / 4 + 2)) (by omega),
    g (c + 8 + 4) (4 * (c / 4 + 3)) (by omega)]

theorem rd128_lw0 (m : Memory) (a : BitVec 64) (len : Nat) (h : 16 ≤ len) :
    m.read128 a = P4 (leWord (readBytes m a len) 0)
      (leWord (readBytes m a len) 1) (leWord (readBytes m a len) 2)
      (leWord (readBytes m a len) 3) := by
  have := rd128_lw m a len 0 h rfl
  rwa [show a + BitVec.ofNat 64 0 = a by simp] at this

theorem rd128_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 16 → P (x + BitVec.ofNat 64 i)) : m'.read128 x = m.read128 x := by
  unfold Mem.read128
  rw [Q772.read64_congr_q809l h x (fun i hi => hx i (by omega)),
    Q772.read64_congr_q809l h (x + 8#64) (fun i hi => by rw [Cx.fadd_q809l 8 i x]; exact hx _ (by omega))]

/-- The rodata bytes from `0x1000440`: the ChaCha constants and the NEON `one`. -/
theorem rod32 (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 32) :
    s.mem.read8 (0x1000440#64 + BitVec.ofNat 64 i) = scriptElfAt (0x440 + i) ∧
      s.mem.perm (0x1000440#64 + BitVec.ofNat 64 i) = some (scriptImg.segments[0]'(by decide +kernel)).perm ∧
      s.mem.metaReadable (0x1000440#64 + BitVec.ofNat 64 i) = true := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x440 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x440 + i)
      = 0x1000440#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  exact ⟨this.2.2, this.1, this.2.1⟩

theorem rod_rb32 (s : State) (h : ImageLoaded s) : readBytes s.mem 0x1000440#64 32 = rodL := by
  unfold readBytes rodL
  exact List.map_congr_left fun i hi => (rod32 s h i (List.mem_range.mp hi)).1

theorem rod_w : leWord rodL 0 = 0x61707865#32 ∧ leWord rodL 1 = 0x3320646e#32 ∧
    leWord rodL 2 = 0x79622d32#32 ∧ leWord rodL 3 = 0x6b206574#32 ∧
    leWord rodL 4 = 1#32 ∧ leWord rodL 5 = 0#32 ∧ leWord rodL 6 = 0#32 ∧ leWord rodL 7 = 0#32 := by
  decide +kernel

theorem rows_P4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    rows (P4 a0 a1 a2 a3) (P4 b0 b1 b2 b3) (P4 c0 c1 c2 c3) (P4 d0 d1 d2 d3) =
      [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3] := by
  simp [rows]

theorem vadd_P4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    vadd (P4 a0 a1 a2 a3) (P4 b0 b1 b2 b3) = P4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  simp [vadd]

theorem vshl_one : vshl (P4 1#32 0#32 0#32 0#32) 2 = P4 4#32 0#32 0#32 0#32 := by
  simp only [vshl, ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3]; rfl

theorem setN_ok : setN.all MI.ok = true := by decide +kernel
theorem setN_s : MI.sops setN = [] := rfl
theorem setN_v : MI.vops setN = [.add 27 27 31, .add 28 27 31, .add 29 28 31, .shl 31 31 2] := by
  decide +kernel

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem setup256N (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64) (ctr : BitVec 32)
    (himg : ∀ b, ImageLoaded (E b))
    (hn : 0 < n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (hct : ∀ b, (E b).mem.read32 nce = ctr)
    (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
    (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
    (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
    (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
    (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a)
    (V : Bool → Vw) (hV : ∀ b, PS (E b) F lo out inp n key nce (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x100938c#64)
      (Fin E F lo out n (fun b => readBytes (E b).mem key 32)
        (fun b => readBytes (E b).mem (nce + 4#64) 12) (fun b => readBytes (E b).mem inp n) ctr) := by
  have hR := X.hR
  obtain ⟨S, hS⟩ : ∃ S : BitVec 64 → Prop, S = stackBelow lo (F + 160#64) := ⟨_, rfl⟩
  have w : ∀ b, Wrote S (E b).mem (V b).m := fun b => hS ▸ (hV b).w
  have cd : ∀ b, Code (V b).m := fun b => X.code' ((w b).mono fun a h => Or.inr (hS ▸ h))
  have inb : ∀ (a : BitVec 64) (len j : Nat), a.toNat + len ≤ 2 ^ 64 → j < len →
      InBuf (a, len) (a + BitVec.ofNat 64 j) := by
    intro a len j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
    have := a.isLt
    rw [toNat_add_of_q809l a j (by omega)]
    omega
  have Rk : ∀ b j, j < 32 → IsReadable (E b).mem (key + BitVec.ofNat 64 j) ∧ ¬ S (key + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨krd b _ (inb key 32 j kb hj), by rw [hS]; exact kns _ (inb key 32 j kb hj)⟩
  have Rn : ∀ b j, j < 16 → IsReadable (E b).mem (nce + BitVec.ofNat 64 j) ∧ ¬ S (nce + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨nrd b _ (inb nce 16 j nb hj), by rw [hS]; exact nns _ (inb nce 16 j nb hj)⟩
  have Rc : ∀ b j, j < 32 → IsReadable (E b).mem (0x1000440#64 + BitVec.ofNat 64 j) ∧
      ¬ S (0x1000440#64 + BitVec.ofNat 64 j) := fun b j hj => by
    obtain ⟨-, hp, hm⟩ := rod32 (E b) (himg b) j hj
    refine ⟨⟨⟨_, hp, rod_perm.2⟩, hm⟩, fun hs => ?_⟩
    have := (X.srw b _ (hS ▸ hs)).1
    rw [hp] at this
    exact rod_perm.1 (Option.some.inj this)
  -- reads through the frame writes
  have CR : ∀ b (a : BitVec 64) (c len : Nat), (∀ j, j < c + len → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.canRead (a + BitVec.ofNat 64 c) len = true := fun b a c len h =>
    canRead_of len _ (fun i hi => by
      rw [Cx.fadd_q809l]; exact readable_congr ((w b).perm _) ((w b).vm _) (h (c + i) (by omega)).1)
  have R64 : ∀ b (a : BitVec 64) (c : Nat), (∀ j, j < c + 8 → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.read64 (a + BitVec.ofNat 64 c) = (E b).mem.read64 (a + BitVec.ofNat 64 c) :=
    fun b a c h => Q772.read64_congr_q809l (P := fun a => ¬ S a) (fun a ha => (w b).rd a ha) _
      (fun i hi => by rw [Cx.fadd_q809l]; exact (h (c + i) (by omega)).2)
  have R128 : ∀ b (a : BitVec 64) (c : Nat), (∀ j, j < c + 16 → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.read128 (a + BitVec.ofNat 64 c) = (E b).mem.read128 (a + BitVec.ofNat 64 c) :=
    fun b a c h => rd128_congr (P := fun a => ¬ S a) (fun a ha => (w b).rd a ha) _
      (fun i hi => by rw [Cx.fadd_q809l]; exact (h (c + i) (by omega)).2)
  have e0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  -- sub sp, sp, #0x40
  refine kpure_q809l hR (fun b => setSp (V b) F) 0x100938c#64 0x1009390#64 0x838c (.addSubImm .W64 .SUB .sp .sp 0x040#12 false) (by decide +kernel) cd (raN.at_q809l _)
    (fun b => by
      rw [Q783.ChN.ex_subsp, (hV b).sp, show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl,
        show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, BitVec.add_sub_cancel]; rfl) ?_
    (hspf := fun b h => by
      show F.toNat ≤ _
      rw [(hV b).sp] at h
      have := toNat_add_of_q809l F 64 (by have := X.fsz; omega)
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl] at h
      omega)
  -- ldp x22, x23, [x5]
  refine kldpX hR 0x1009390#64 0x1009394#64 0x8390 22#5 23#5 5#5 0#64 (0x1000440#64 + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl (fun b => by simp only [setSp]; rw [(hV b).x5])
    (fun b => CR b _ 0 8 (fun j hj => Rc b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact CR b _ 8 8 (fun j hj => Rc b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rc b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact R64 b _ 8 (fun j hj => Rc b j (by omega))) ?_
  -- ld1 {v24.4s}, [x5], #16
  refine kld1 hR 0x1009394#64 0x1009398#64 0x8394 2#2 1 5#5 24#5 true 0x1000440#64 (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, if_false]; exact (hV b).x5)
    (fun b => by have := CR b 0x1000440#64 0 16 (fun j hj => Rc b j (by omega)); rwa [e0] at this) ?_
  -- ldp x24, x25, [x3]
  refine kldpX hR 0x1009398#64 0x100939c#64 0x8398 24#5 25#5 3#5 0#64 (key + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x3)
    (fun b => CR b _ 0 8 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact CR b _ 8 8 (fun j hj => Rk b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact R64 b _ 8 (fun j hj => Rk b j (by omega))) ?_
  -- ldp x26, x27, [x3, #16]
  refine kldpX hR 0x100939c#64 0x10093a0#64 0x839c 26#5 27#5 3#5 0x10#64 (key + BitVec.ofNat 64 16)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 16))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 24)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x3)
    (fun b => CR b _ 16 8 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact CR b _ 24 8 (fun j hj => Rk b j (by omega)))
    (fun b => R64 b _ 16 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact R64 b _ 24 (fun j hj => Rk b j (by omega))) ?_
  -- ld1 {v25.4s, v26.4s}, [x3]
  refine kld1n hR 0x10093a0#64 0x10093a4#64 0x83a0 2#2 2 3#5 25#5 0#5 key (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_false]; exact (hV b).x3)
    (fun b => by have := CR b key 0 32 (fun j hj => Rk b j (by omega)); rwa [e0] at this) ?_
  -- ldp x28, x30, [x4]
  refine kldpX hR 0x10093a4#64 0x10093a8#64 0x83a4 28#5 30#5 4#5 0#64 (nce + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x4)
    (fun b => CR b _ 0 8 (fun j hj => Rn b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact CR b _ 8 8 (fun j hj => Rn b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rn b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact R64 b _ 8 (fun j hj => Rn b j (by omega))) ?_
  -- ld1 {v27.4s}, [x4]
  refine kld1n hR 0x10093a8#64 0x10093ac#64 0x83a8 2#2 1 4#5 27#5 0#5 nce (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_false]; exact (hV b).x4)
    (fun b => by have := CR b nce 0 16 (fun j hj => Rn b j (by omega)); rwa [e0] at this) ?_
  -- ld1 {v31.4s}, [x5]
  refine kld1n hR 0x10093ac#64 0x10093b0#64 0x83ac 2#2 1 5#5 31#5 0#5 (0x1000440#64 + BitVec.ofNat 64 (1 * 16))
    (by decide +kernel) cd (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false])
    (fun b => CR b _ 16 16 (fun j hj => Rc b j (by omega))) ?_
  -- the counter vectors and the increment
  refine kmi_q809l hR setN setN_ok 0x83b0 0x10093b0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) cd (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  rw [show 0x10093b0#64 + BitVec.ofNat 64 (4 * setN.length) = 0x10093c0#64 from rfl]
  simp only [foldl_mi_q809l, setN_s, setN_v, List.foldl_nil]
  refine loop256_q809l X raN _ _ _ ctr 0 _ (fun b => ?_)
  -- the loop-head invariant
  have hv := hV b
  have r2 : ∀ q, q < 2 → (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * q)) =
      sw (initState (readBytes (E b).mem key 32) (ctr + BitVec.ofNat 32 0) (readBytes (E b).mem (nce + 4#64) 12)) q := by
    intro q hq
    rw [initState_eq, pkw _ _ 32 q (by omega), rod_rb32 _ (himg b)]
    obtain _|_|q := q
    · rw [rod_w.1, rod_w.2.1]; rfl
    · rw [rod_w.2.2.1, rod_w.2.2.2.1]; rfl
    · omega
  have vk : (V b).m.read128 key = P4 (leWord (readBytes (E b).mem key 32) 0)
      (leWord (readBytes (E b).mem key 32) 1) (leWord (readBytes (E b).mem key 32) 2)
      (leWord (readBytes (E b).mem key 32) 3) := by
    have := R128 b key 0 (fun j hj => Rk b j (by omega))
    rw [e0] at this
    rw [this, rd128_lw0 _ _ 32 (by omega)]
  have vk2 : (V b).m.read128 (key + BitVec.ofNat 64 16) = P4 (leWord (readBytes (E b).mem key 32) 4)
      (leWord (readBytes (E b).mem key 32) 5) (leWord (readBytes (E b).mem key 32) 6)
      (leWord (readBytes (E b).mem key 32) 7) := by
    rw [R128 b key 16 (fun j hj => Rk b j (by omega)), rd128_lw _ _ 32 16 (by omega) rfl]
  have rdN : ∀ i, i < 3 → leWord (readBytes (E b).mem (nce + 4#64) 12) i
      = (E b).mem.read32 (nce + BitVec.ofNat 64 (4 + 4 * i)) := fun i hi => by
    rw [leWord_rb _ _ _ _ (by omega), Cx.fadd_q809l]
  have vn : (V b).m.read128 nce = P4 ctr (leWord (readBytes (E b).mem (nce + 4#64) 12) 0)
      (leWord (readBytes (E b).mem (nce + 4#64) 12) 1) (leWord (readBytes (E b).mem (nce + 4#64) 12) 2) := by
    have := R128 b nce 0 (fun j hj => Rn b j (by omega))
    rw [e0] at this
    rw [this, rd128_P4, rdN 0 (by omega), rdN 1 (by omega), rdN 2 (by omega), hct b, Cx.fadd_q809l 8 4 nce]
  have vc : (V b).m.read128 0x1000440#64 = P4 0x61707865#32 0x3320646e#32 0x79622d32#32 0x6b206574#32 := by
    have := R128 b 0x1000440#64 0 (fun j hj => Rc b j (by omega))
    rw [e0] at this
    rw [this, rd128_lw0 _ _ 32 (by omega), rod_rb32 _ (himg b)]
    simp only [rod_w]
  have v1 : (V b).m.read128 (0x1000440#64 + BitVec.ofNat 64 (1 * 16)) = P4 1#32 0#32 0#32 0#32 := by
    rw [R128 b _ 16 (fun j hj => Rc b j (by omega)), rd128_lw _ _ 32 16 (by omega) rfl, rod_rb32 _ (himg b)]
    simp only [Nat.reduceDiv, Nat.reduceAdd, rod_w]
  have hlt : 64 * 0 < n := by omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_, fun j a c => by
      have ne : ∀ t : BitVec 5, 16 ≤ t.toNat → (j = t) = False := fun t ht => eq_false (fun h => by rw [h] at c; omega)
      simp only [setR, setSp, Poly.set, ldv, vrun, VOp.f, List.foldl, vupd, ne 24#5 (by decide), ne 25#5 (by decide),
        ne 26#5 (by decide), ne 27#5 (by decide), ne 28#5 (by decide), ne 29#5 (by decide), ne 31#5 (by decide),
        ne 27 (by decide), ne 28 (by decide), ne 29 (by decide), ne 31 (by decide), ne (25#5 + 1#5) (by decide),
        if_false]
      exact (hV b).v j, ?_⟩, ?_, ?_, hlt, len_rb _ _ _, nw, by simp [readBytes], ?_⟩,
    ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false, ldv, vrun, VOp.f,
    List.foldl, vupd]
  · exact hv.x29
  · exact hv.sv
  · exact hv.r31
  · exact (w b).mono fun a h => Or.inr (hS ▸ h)
  · rw [hv.x0]; simp
  · rw [hv.x1]; simp
  · simp only [Nat.mul_zero, Nat.sub_zero, List.drop_zero, BitVec.add_zero]
    unfold readBytes
    refine List.map_congr_left fun j hj => (w b).rd _ ?_
    rw [hS]; exact X.nsi _ (inb inp n j X.inn (List.mem_range.mp hj))
  · rw [hv.x2]; simp
  · rw [initState_eq]
    obtain _|_|_|_|_|_|_|_|q := q
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 32 0 (by omega), rod_rb32 _ (himg b), rod_w.1, rod_w.2.1]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 32 1 (by omega), rod_rb32 _ (himg b), rod_w.2.2.1, rod_w.2.2.2.1]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 32 0 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 32 1 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 2)) = _
      rw [pkw _ _ 32 2 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 3)) = _
      rw [pkw _ _ 32 3 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 0) = pk (ctr + BitVec.ofNat 32 0)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 0)
      rw [read64_pk, Cx.fadd_q809l 0 4 nce, rdN 0 (by omega), BitVec.add_zero, BitVec.add_zero, hct b]
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 8) = pk (leWord (readBytes (E b).mem (nce + 4#64) 12) 1)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 2)
      rw [read64_pk, Cx.fadd_q809l 8 4 nce, rdN 1 (by omega), rdN 2 (by omega)]
    · omega
  · rw [vc, vk, vk2, vn, v1, vadd_P4, rows_P4, initState_eq]
    simp only [BitVec.add_zero]
  · rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, rows_P4, initState_eq]
    simp only [BitVec.add_zero, BitVec.add_assoc]; rfl
  · rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, vadd_P4, rows_P4, initState_eq]
    simp only [BitVec.add_zero, BitVec.add_assoc]; rfl
  · rw [v1, vshl_one]


end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Main
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `ChaCha20_ctr32_neon` (`0x1009360`), the `ctr32Neon` field of `ChachaOk`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem returnSites_neon : returnSites ctr32NeonAddr = [0x1004cbc#64, 0x1004d18#64] := by
  decide +kernel

end Q794N

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN Q794N in
theorem Q794N.ctr32NeonOk (k : State → State) : PlainCall (kernelProgram k) ctr32NeonAddr ctrShape
    (fun p s => 192 ≤ p.arg.n ∧ p.arg.ctr.toNat + (p.arg.n + 63) / 64 ≤ 2 ^ 32 ∧
      readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat ∧
      SameOrDisjoint (p.arg.out, p.arg.n) (p.arg.inp, p.arg.n))
    (fun p s₀ => plainSecOut p.sec p.stackLo (ctrShape p) (fun _ => False) s₀)
    (fun p s₀ s => BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) s₀) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hsp1, hra1, ⟨hpre1, hn, nw, hle1, sod⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, -, -, hle2, -⟩⟩ := h2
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
  have hpc : ∀ b, (E b).pc = 0x1009360#64 :=
    @both (fun s => s.pc = 0x1009360#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (ctrShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (ctrShape p) s) hpre1 hpre2
  have hle : ∀ b, readLe (E b).mem p.arg.nonce 4 = p.arg.ctr.toNat :=
    @both (fun s => readLe s.mem p.arg.nonce 4 = p.arg.ctr.toNat) hle1 hle2
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = s1.regs.read 30 :=
    @both (fun s => s.regs.read 30 = s1.regs.read 30) rfl h30
  have hR : Run E E := ⟨hrun, hdit⟩
  have hra1' : s1.regs.read 30 = 0x1004cbc#64 ∨ s1.regs.read 30 = 0x1004d18#64 := by
    rw [returnSites_neon] at hra1
    rcases List.mem_cons.mp hra1 with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  have raO : RaOut E := by
    intro pc a c b e
    rw [hra b] at e
    rcases hra1' with h | h
    · rw [e, h] at a; exact absurd a (by decide)
    · rw [e, h] at a; exact absurd a (by decide)
  have raN : RaOutN E := by
    intro pc a c b e
    rw [hra b] at e
    rcases hra1' with h | h
    · rw [e, h] at a; exact absurd a (by decide)
    · rw [e, h] at a; exact absurd a (by decide)
  -- the entry facts
  have xr : ∀ b (i : Nat) (h : i < 5),
      (E b).regs.read (BitVec.ofNat 5 i) = (ctrShape p).args[i]'(by simp [ctrShape]; omega) :=
    fun b i h => (pre b).1.1 i _ (by omega)
  have bnd : ∀ x ∈ (ctrShape p).ins ++ (ctrShape p).outs, x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    exact h
  have mi : (p.arg.inp, p.arg.n) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mk' : (p.arg.key, 32) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mn : (p.arg.nonce, 16) ∈ (ctrShape p).ins := by simp [ctrShape]
  have mo : (p.arg.out, p.arg.n) ∈ (ctrShape p).outs := by simp [ctrShape]
  have bi := bnd _ (List.mem_append_left _ mi)
  have bk := (bnd _ (List.mem_append_left _ mk')).2
  have bn := (bnd _ (List.mem_append_left _ mn)).2
  have bo := bnd _ (List.mem_append_right _ mo)
  have hrd : ∀ b, ∀ x ∈ (ctrShape p).ins, ∀ a, InBuf x a → IsReadable (E b).mem a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h
  have hrwo : ∀ b a, InBuf (p.arg.out, p.arg.n) a → IsRw (E b).mem a := fun b a ha => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h _ mo a ha
  have hnstk : ∀ x ∈ (ctrShape p).ins ++ (ctrShape p).outs, ∀ a, InBuf x a → ¬ stackBelow p.stackLo SP a := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hneed : p.stackLo.toNat + 1024 ≤ SP.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [hsp] at h; exact h
  have hstk : ∀ b a, stackBelow p.stackLo SP a → IsRw (E b).mem a ∧ ¬ InImage a := fun b => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
    have h2 := h.2.2; rw [hsp] at h2; exact h2
  -- the frame
  obtain ⟨F, hF⟩ : ∃ F, F = SP - 160#64 := ⟨_, rfl⟩
  have Fn : F.toNat = SP.toNat - 160 := by
    rw [hF, BitVec.toNat_sub, show (160#64).toNat = 160 from rfl]
    have := SP.isLt
    omega
  have FS : F + 160#64 = SP := by rw [hF]; exact BitVec.sub_add_cancel _ _
  have X : Cx E F p.stackLo p.arg.out p.arg.inp p.arg.n := by
    refine ⟨hR, raO, fun b => (hra b).trans (hra false).symm, fun b => by rw [FS]; exact hsp b,
      al16 F (by rw [Fn]; rw [hSPd] at *; omega), by have := SP.isLt; omega,
      fun c hc => ?_, fun b a h => (hstk b a (by rw [← FS]; exact h)).1,
      fun b => code_of_loaded_q809l (hiE b), bo.2, bi.2, bo.1, hrwo,
      fun b a h => hrd b _ mi a h, fun a h => by rw [FS]; exact hnstk _ (List.mem_append_right _ mo) a h,
      fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mi) a h, sod⟩
    unfold stackBelow
    rw [FS, toNat_add_of_q809l F c (by have := SP.isLt; omega), Fn]
    omega
  have goalR : Reach k E E (fun T => ∀ b, Ret' (Foot (ctrShape p) p.stackLo (E b).sp) (E b) (T b) ∧
      (BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
        BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
        readBytes (T b).mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) (E b))) := by
    have start : (fun b => mk (E b) (ofState (E b)) 0x1009360#64) = E := by
      funext b; rw [← hpc b]; exact mk_ofState _
    have hct : ∀ b, (E b).mem.read32 p.arg.nonce = p.arg.ctr := fun b => by
      apply BitVec.eq_of_toNat_eq
      rw [← readLe4, hle b]
    have kns : ∀ a, InBuf (p.arg.key, 32) a → ¬ stackBelow p.stackLo (F + 160#64) a :=
      fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mk') a h
    have nns : ∀ a, InBuf (p.arg.nonce, 16) a → ¬ stackBelow p.stackLo (F + 160#64) a :=
      fun a h => by rw [FS]; exact hnstk _ (List.mem_append_left _ mn) a h
    have B := proN (k := k) (Q := Fin' E F p.stackLo p.arg.out p.arg.n
        (fun b => readBytes (E b).mem p.arg.key 32) (fun b => readBytes (E b).mem (p.arg.nonce + 4#64) 12)
        (fun b => readBytes (E b).mem p.arg.inp p.arg.n) p.arg.ctr)
      X raN p.arg.key p.arg.nonce (fun b => xr b 0 (by omega))
      (fun b => xr b 1 (by omega)) (fun b => xr b 2 (by omega)) (fun b => xr b 3 (by omega))
      (fun b => xr b 4 (by omega))
      (fun V hV _ => reach_mono' (setup256N X raN p.arg.key p.arg.nonce p.arg.ctr hiE (by omega) nw hct
        bk bn (fun b a h => hrd b _ mk' a h) (fun b a h => hrd b _ mn a h) kns nns V hV) fun T h => h.fin')
      (fun V hV h512 => path512_q809l X raN p.arg.key p.arg.nonce p.arg.ctr hiE h512 nw hct bk bn
        (fun b a h => hrd b _ mk' a h) (fun b a h => hrd b _ mn a h) kns nns (by omega) V hV)
    rw [start] at B
    refine reach_mono' B fun T hT b => ⟨?_, fun _ _ => (hT b).2⟩
    have R := (hT b).1
    refine ⟨R.pc, R.regs, R.sp, R.vregs, R.status, R.tp, R.fpsr, R.dit, R.excl, R.os,
      R.mem.mono fun a h => ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨_, mo, h⟩
    · right; rw [hsp b, ← FS]; exact h
  exact (by rw [← E1, ← E2]; exact leaf_finish' (extra := fun b s =>
    BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      BufDisjoint (p.arg.out, p.arg.n) (p.arg.nonce, 16) →
      readBytes s.mem p.arg.out p.arg.n = chOut p.arg (p.arg.nonce + 4#64) (E b)) hlowE hiE hrun pre goalR)
end

section
-- module Solutions.Q809L.Q809W.Leaf
open Arm64 ChachaPolyCt

theorem ChachaPolyCt.chachaOk_dev :
    ∀ k, KernelOk k → ChachaOk (kernelProgram k) := fun k _ =>
  ⟨Q783.chacha20Ok_of k (Q783.ctr32NohwOk k) (Q794N.ctr32NeonOk k), Q783.ctr32NohwOk k,
    Q794N.ctr32NeonOk k⟩
end

theorem solution : type_of% @ChachaPolyCt.chachaOk_dev := @ChachaPolyCt.chachaOk_dev
