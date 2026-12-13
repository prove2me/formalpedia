-- Prove2me | solution 1 for ChachaPolyCt.exists_polyOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:48.950773+00:00
-- url     : https://prove2.me/submissions/495455d4-09ad-41ef-b10b-3476333956f9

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
import Theorems.hex_fa.hex_db.Thm_Q772_Poly_ap_q809l
import Theorems.hex_a9.hex_ae.Thm_Q772_Poly_at_add_q809l
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_08.hex_9f.Thm_Q772_Poly_ex_cmpi_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_b5.hex_eb.Thm_Q772_Poly_finish_ct_q809l
import Theorems.hex_da.hex_3b.Thm_Q772_Poly_inR_inv_q809l
import Theorems.hex_11.hex_d2.Thm_Q772_Poly_inR_q809l
import Theorems.hex_69.hex_74.Thm_Q772_Poly_kblk_q809l
import Theorems.hex_ec.hex_33.Thm_Q772_Poly_kldpPost_q809l
import Theorems.hex_fd.hex_c3.Thm_Q772_Poly_kldpW_q809l
import Theorems.hex_19.hex_5f.Thm_Q772_Poly_kldpX_sp_q809l
import Theorems.hex_3f.hex_ef.Thm_Q772_Poly_kldrW_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_d3.hex_a6.Thm_Q772_Poly_kstpW_q809l
import Theorems.hex_06.hex_df.Thm_Q772_Poly_kstr_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_52.hex_b4.Thm_Q772_Poly_mulSeg_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_60.hex_74.Thm_Q772_Poly_s_add32_q809l
import Theorems.hex_46.hex_f3.Thm_Q772_Poly_s_andi32_q809l
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_3c.hex_f9.Thm_Q772_Wrote_w32_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_bc.hex_a5.Thm_Q772_canRead_rw_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_78.hex_07.Thm_Q772_code_of_loaded_q809l
import Theorems.hex_7f.hex_4f.Thm_Q772_read32_write32_apart_q809l
import Theorems.hex_24.hex_b4.Thm_Q772_read32_write32_same_q809l
import Theorems.hex_ea.hex_1a.Thm_Q772_read32_write64_apart_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l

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
-- module Solutions.Q809L.Q772.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem inRange_add (x : BitVec 64) (n i : Nat) (h : x.toNat + n < 2 ^ 64) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_of_q809l x i (by omega)]
  omega

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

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
-- module Solutions.Q809L.Q772.Leaf
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem canRead1 {m : Memory} {a : BitVec 64} (h : IsReadable m a) : m.canRead a 1 = true := by
  obtain ⟨⟨p, hp, hr⟩, hm⟩ := h
  unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
  rw [hp]
  simp [Mem.allPerm, Mem.allMetaReadable, hr, hm]

/-! ## What a leaf call keeps -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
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


theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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

theorem canRead4 {m : Memory} {a : BitVec 64} (h : ∀ i, i < 4 → IsReadable m (a + BitVec.ofNat 64 i)) :
    m.canRead a 4 = true := by
  have h0 : IsReadable m a := by simpa using h 0 (by omega)
  have h1 : IsReadable m (a + 1#64) := h 1 (by omega)
  have h2 : IsReadable m (a + 1#64 + 1#64) := by
    rw [BitVec.add_assoc]; exact h 2 (by omega)
  have h3 : IsReadable m (a + 1#64 + 1#64 + 1#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact h 3 (by omega)
  obtain ⟨⟨p0, e0, r0⟩, m0⟩ := h0
  obtain ⟨⟨p1, e1, r1⟩, m1⟩ := h1
  obtain ⟨⟨p2, e2, r2⟩, m2⟩ := h2
  obtain ⟨⟨p3, e3, r3⟩, m3⟩ := h3
  unfold Mem.canRead
  simp only [Mem.allPerm, Mem.allMetaReadable, e0, e1, e2, e3, r0, r1, r2, r3, m0, m1, m2, m3,
    Bool.and_self, Option.getD]
  try rfl

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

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
-- module Solutions.Q809L.Q772.PolyArithI
/-! # q772 Poly1305: the five masked limbs of `init` are the clamped `r` (copied from q679) -/

namespace Q772.Poly

open Poly1305Boringssl

theorem and_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) &&& (2 ^ n * d + c) = 2 ^ n * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split <;> simp [Nat.testBit_and]

theorem split_at (n x : Nat) : x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm

theorem and_low (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- `k &&& 0x0ffffffc` for a 32-bit `k`. -/
theorem and_fffffc (k : Nat) : k &&& 0x0ffffffc = 4 * (k / 4 % 2 ^ 26) := by
  have e := and_split 2 (k % 2 ^ 2) (k / 2 ^ 2) 0 (2 ^ 26 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 2 k, and_low, Nat.and_zero] at e
  rw [show (0x0ffffffc : Nat) = 2 ^ 2 * (2 ^ 26 - 1) + 0 by norm_num, e]
  norm_num

theorem clamp_eq (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32) :
    clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) =
      k0 % 2 ^ 28 + 2 ^ 32 * (4 * (k1 / 4 % 2 ^ 26)) + 2 ^ 64 * (4 * (k2 / 4 % 2 ^ 26)) +
        2 ^ 96 * (4 * (k3 / 4 % 2 ^ 26)) := by
  unfold clamp
  have e : k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3 =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * k3 + k2) + k1) + k0 := by ring
  rw [e, show (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 0x0ffffffc + 0x0ffffffc) + 0x0ffffffc) + (2 ^ 28 - 1) by norm_num,
    and_split 32 _ _ _ _ h0 (by norm_num), and_split 32 _ _ _ _ h1 (by norm_num),
    and_split 32 _ _ _ _ h2 (by norm_num), and_low, and_fffffc, and_fffffc, and_fffffc]
  ring

/-- `x &&& 0xffffff03` for `x < 2^26`. -/
theorem and_m1 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffff03 = x % 4 + 2 ^ 8 * (x / 2 ^ 8) := by
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 2 - 1) (2 ^ 24 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, and_low] at e
  rw [show (0xffffff03 : Nat) = 2 ^ 8 * (2 ^ 24 - 1) + (2 ^ 2 - 1) by norm_num, e]
  omega

/-- `x &&& 0xffffc0ff` for `x < 2^26`. -/
theorem and_m2 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffc0ff = x % 2 ^ 8 + 2 ^ 14 * (x / 2 ^ 14) := by
  have e1 := and_split 6 (x / 2 ^ 8 % 2 ^ 6) (x / 2 ^ 8 / 2 ^ 6) 0 (2 ^ 18 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 8), and_low, Nat.and_zero] at e1
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 8 - 1) (2 ^ 6 * (2 ^ 18 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, e1] at e
  rw [show (0xffffc0ff : Nat) = 2 ^ 8 * (2 ^ 6 * (2 ^ 18 - 1) + 0) + (2 ^ 8 - 1) by norm_num, e]
  omega

/-- `x &&& 0xfff03fff` for `x < 2^26`. -/
theorem and_m3 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xfff03fff = x % 2 ^ 14 + 2 ^ 20 * (x / 2 ^ 20) := by
  have e1 := and_split 6 (x / 2 ^ 14 % 2 ^ 6) (x / 2 ^ 14 / 2 ^ 6) 0 (2 ^ 12 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 14), and_low, Nat.and_zero] at e1
  have e := and_split 14 (x % 2 ^ 14) (x / 2 ^ 14) (2 ^ 14 - 1) (2 ^ 6 * (2 ^ 12 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 14 x, and_low, e1] at e
  rw [show (0xfff03fff : Nat) = 2 ^ 14 * (2 ^ 6 * (2 ^ 12 - 1) + 0) + (2 ^ 14 - 1) by norm_num, e]
  omega

theorem divmod_ex (k n : Nat) (hn : 0 < n) : ∃ q r, r < n ∧ k = r + n * q :=
  ⟨k / n, k % n, Nat.mod_lt _ hn, (Nat.mod_add_div k n).symm⟩

theorem chunk3 (k : Nat) (hk : k < 2 ^ 32) : ∃ A B C, A < 2 ^ 26 ∧ B < 4 ∧ C < 16 ∧
    k = A + 2 ^ 26 * B + 2 ^ 28 * C := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ 26) (by norm_num)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 4 (by norm_num)
  exact ⟨r1, r2, q2, h1, h2, by omega, by ring⟩

theorem chunk4 (k a b c : Nat) (hk : k < 2 ^ 32) (habc : 2 ^ a * 2 ^ b * 2 ^ c = 2 ^ 28) :
    ∃ x y z w, x < 2 ^ a ∧ y < 2 ^ b ∧ z < 2 ^ c ∧ w < 16 ∧
      k = x + 2 ^ a * y + 2 ^ a * 2 ^ b * z + 2 ^ 28 * w := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ a) (by positivity)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 (2 ^ b) (by positivity)
  obtain ⟨q3, r3, h3, rfl⟩ := divmod_ex q2 (2 ^ c) (by positivity)
  refine ⟨r1, r2, r3, q3, h1, h2, h3, ?_, by rw [← habc]; ring⟩
  have e : r1 + 2 ^ a * (r2 + 2 ^ b * (r3 + 2 ^ c * q3)) =
      r1 + 2 ^ a * r2 + 2 ^ a * 2 ^ b * r3 + 2 ^ 28 * q3 := by rw [← habc]; ring
  rw [e] at hk
  have : 2 ^ 28 * q3 < 2 ^ 28 * 16 := by omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem chunk4a (k : Nat) (hk : k < 2 ^ 32) : ∃ D E G H, D < 4 ∧ E < 2 ^ 18 ∧ G < 2 ^ 8 ∧ H < 16 ∧
    k = D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H := chunk4 k 2 18 8 hk (by norm_num)

theorem chunk4b (k : Nat) (hk : k < 2 ^ 32) : ∃ I J L M, I < 4 ∧ J < 2 ^ 12 ∧ L < 2 ^ 14 ∧ M < 16 ∧
    k = I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M := chunk4 k 2 12 14 hk (by norm_num)

theorem chunk4c (k : Nat) (hk : k < 2 ^ 32) : ∃ N P U T, N < 4 ∧ P < 2 ^ 6 ∧ U < 2 ^ 20 ∧ T < 16 ∧
    k = N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T := chunk4 k 2 6 20 hk (by norm_num)

set_option maxHeartbeats 4000000 in
theorem init_limbs (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32)
    (h3 : k3 < 2 ^ 32) :
    iR0 k0 ≤ 0x3ffffff ∧ iR1 k0 k1 ≤ 0x3ffff03 ∧ iR2 k1 k2 ≤ 0x3ffc0ff ∧ iR3 k2 k3 ≤ 0x3f03fff ∧
      iR4 k3 ≤ 0x00fffff ∧
      iR0 k0 + 2 ^ 26 * iR1 k0 k1 + 2 ^ 52 * iR2 k1 k2 + 2 ^ 78 * iR3 k2 k3 + 2 ^ 104 * iR4 k3 =
        clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) := by
  rw [clamp_eq k0 k1 k2 k3 h0 h1 h2]
  simp only [iR0, iR1, iR2, iR3, iR4]
  rw [and_m1 _ (Nat.mod_lt _ (by norm_num)), and_m2 _ (Nat.mod_lt _ (by norm_num)),
    and_m3 _ (Nat.mod_lt _ (by norm_num))]
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := chunk3 k0 h0
  obtain ⟨D, E, G, H, hD, hE, hG, hH, rfl⟩ := chunk4a k1 h1
  obtain ⟨I, J, L, M, hI, hJ, hL, hM, rfl⟩ := chunk4b k2 h2
  obtain ⟨N, P, U, T, hN, hP, hU, hT, rfl⟩ := chunk4c k3 h3
  -- the 26-bit windows the code extracts
  have x1 : ((A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6) % 2 ^ 26 =
      B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E := by
    rw [show (A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 = B + 4 * C by omega]
    rw [show B + 4 * C + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6 =
      (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) + 2 ^ 26 * (G + 2 ^ 8 * H) by ring]
    omega
  have x2 : ((D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12) % 2 ^ 26 =
      G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J := by
    rw [show (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 = G + 2 ^ 8 * H by omega]
    rw [show G + 2 ^ 8 * H + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12 =
      (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) + 2 ^ 26 * (L + 2 ^ 14 * M) by ring]
    omega
  have x3 : ((I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18) % 2 ^ 26 =
      L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P := by
    rw [show (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 = L + 2 ^ 14 * M by omega]
    rw [show L + 2 ^ 14 * M + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18 =
      (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) + 2 ^ 26 * (U + 2 ^ 20 * T) by ring]
    omega
  rw [x1, x2, x3]
  clear x1 x2 x3
  have c1 : (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) % 4 + 2 ^ 8 * ((B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) / 2 ^ 8) =
      B + 2 ^ 8 * E := by omega
  have c2 : (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) % 2 ^ 8 +
      2 ^ 14 * ((G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) / 2 ^ 14) = G + 2 ^ 14 * J := by omega
  have c3 : (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) % 2 ^ 14 +
      2 ^ 20 * ((L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) / 2 ^ 20) = L + 2 ^ 20 * P := by omega
  have c0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 26 = A := by omega
  have c4 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 2 ^ 8 % 2 ^ 20 = U := by omega
  have d0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 28 = A + 2 ^ 26 * B := by omega
  have d1 : (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 4 % 2 ^ 26 = E + 2 ^ 18 * G := by omega
  have d2 : (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 4 % 2 ^ 26 = J + 2 ^ 12 * L := by omega
  have d3 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 4 % 2 ^ 26 = P + 2 ^ 6 * U := by omega
  rw [c0, c1, c2, c3, c4, d0, d1, d2, d3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  ring

end Q772.Poly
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

theorem ex_andi32 (mask : BitVec 64) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mk E V pc)
      = mk E (setR V d (zx (lo32 (V.r n) &&& lo32 mask))) pc' := by
  simp only [execInstPure, execLogicalImm, r32 E V pc n hn, evalLogical, Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  refine congrArg (fun x => mk E (setR V d (zx x)) pc') ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lo32, zx, hi, BitVec.getLsbD_setWidth]

theorem ex_andi64 (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mk E V pc)
      = mk E (setR V d (V.r n &&& mask)) pc' := by
  simp only [execInstPure, execLogicalImm, r64_q809l E V pc n hn, evalLogical, Bool.false_eq_true, if_false]
  exact w64 E V pc pc' d _ hd hpc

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

theorem ex_ubfx32 (immr imms : Nat) (x : BitVec 32)
    (hx : lo32 (evalBitfield .W32 .UBFM (zx (lo32 (V.r d))) (zx (lo32 (V.r n))) immr imms) = x) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) immr imms) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  subst hx
  simp only [execInstPure, execBitfield, r32 E V pc n hn, r32 E V pc d hd]
  exact w32 E V pc pc' d _ hd hpc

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

theorem ex_extr32 (lsb : Nat) (x : BitVec 32)
    (hx : x = ((lo32 (V.r n) ++ lo32 (V.r m)) >>> (lsb % 32)).truncate 32) :
    execInstPure (.extr .W32 (.gpr d) (.gpr n) (.gpr m) lsb) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  have a : ∀ j : BitVec 5, (j == 31#5) = false → (mk E V pc).readReg32 (.gpr j) = lo32 (V.r j) := by
    intro j hj
    simp only [CpuState.readReg32, CpuState.readReg64, hj, Bool.false_eq_true, if_false]
    rfl
  simp only [execInstPure, a n hn, a m hm]
  rw [w32 E V pc pc' d _ hd hpc, hx]
  refine congrArg (fun x => mk E (setR V d (zx x)) pc') ?_
  exact lo32_zx_q809l _

omit hn

theorem ex_neg32 :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (zx (0#32 - lo32 (V.r m)))) pc' := by
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
    rw [lo32_zx_q809l]
    simp [shift32]
  have z : (mk E V pc).readReg .W32 .xzr = zx 0#32 := rfl
  simp only [execInstPure, execAddSubShift, r32 E V pc m hm, z, s, evalAddSub,
    Bool.false_eq_true, if_false, if_true]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx 0#32))
    (~~~(lo32 (zx (lo32 (V.r m))))) true).1)))) pc' = _
  rw [lo32_zx_q809l, lo32_zx_q809l, lo32_zx_q809l, subc32]

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

theorem kldrQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n : BitVec 5) (off ea : BitVec 64) (x : Bool → BitVec 128)
    (hdec : decode (word o) = some (.ldrSimd .Q128 d (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hr : ∀ b, (V b).m.canRead ea 16 = true) (hv : ∀ b, (V b).m.read128 ea = x b)
    (h : Reach k s₀ (fun b => mk (E b) (setVr (V b) d (x b)) pc') Q)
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
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 16 = true := hr
  have rs : ∀ b, (mk (E b) (V b) pcv).mem.readSimdSized .Q128 ea = x b := hv
  refine kstep hR _ pcv pc' o _ [.memRead ea 16] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, hev b, SimdMemSize.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rs b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, SimdMemSize.bytes, c b,
      Bool.not_true, Bool.false_eq_true, if_false]

theorem kstrQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n : BitVec 5) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.strSimd .Q128 d (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hw : ∀ b, RwN (V b).m ea 16) (hm : ∀ b, m' b = (V b).m.write128 ea ((V b).v d))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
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
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw_q809l (hw b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, hev b, SimdMemSize.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, SimdMemSize.bytes, c b,
      Bool.not_true, Bool.false_eq_true, if_false]

end Q772.Poly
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

end Q794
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

theorem off_lt (a : BitVec 64) : off a < 64 := by unfold off; omega

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem slice_rb (m : Memory) (a : BitVec 64) (n i k : Nat) (h : i + k ≤ n) :
    ((readBytes m a n).drop i).take k = readBytes m (a + BitVec.ofNat 64 i) k := by
  apply List.ext_getElem
  · simp [len_rb]; omega
  · intro j h1 h2
    simp [readBytes, BitVec.ofNat_add, BitVec.add_assoc]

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

theorem u32_rb (m : Memory) (a : BitVec 64) (o j : Nat) (h : o + j + 4 ≤ 512) :
    u32At ((readBytes m a 512).drop o) j = (m.read32 (a + BitVec.ofNat 64 (o + j))).toNat := by
  unfold u32At
  rw [List.drop_drop, slice_rb _ _ _ _ _ h, le_rb4]

theorem u32_take (S : List (BitVec 8)) (n j : Nat) (h : j + 4 ≤ n) :
    u32At (S.take n) j = u32At S j := by
  unfold u32At
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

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

theorem le_rb8 (m : Memory) (a : BitVec 64) :
    leBytesToNum (readBytes m a 8) = (m.read32 a).toNat + 2 ^ 32 * (m.read32 (a + 4#64)).toNat := by
  rw [show (8 : Nat) = 4 + 4 from rfl, rb_add, le_append, len_rb, le_rb4, le_rb4]
  all_goals rw [show (256 : Nat) ^ 4 = 2 ^ 32 by decide]

theorem le_rb16 (m : Memory) (a : BitVec 64) :
    leBytesToNum (readBytes m a 16) = (m.read32 a).toNat + 2 ^ 32 * (m.read32 (a + 4#64)).toNat +
      2 ^ 64 * (m.read32 (a + 8#64)).toNat + 2 ^ 96 * (m.read32 (a + 12#64)).toNat := by
  rw [show (16 : Nat) = 4 + 4 + 4 + 4 from rfl, rb_add, rb_add, rb_add]
  simp only [le_append, len_rb, le_rb4, List.length_append]
  all_goals rw [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, show (256 : Nat) ^ (4 + 4) = 2 ^ 64 by decide,
    show (256 : Nat) ^ (4 + 4 + 4) = 2 ^ 96 by decide]
  all_goals rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMemW
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

section
variable (m : Memory) (B : BitVec 64) (j o : Nat)

theorem r32_w32 (v : BitVec 32) (h : j + 4 ≤ o ∨ o + 4 ≤ j) (hj : j + 4 < 2 ^ 32)
    (ho : o + 4 < 2 ^ 32) : (m.write32 (at_ B o) v).read32 (at_ B j) = m.read32 (at_ B j) :=
  read32_write32_apart_q809l m _ _ v (ap_q809l B j 4 o 4 h hj ho)

theorem r32_w64 (v : BitVec 64) (h : j + 4 ≤ o ∨ o + 8 ≤ j) (hj : j + 4 < 2 ^ 32)
    (ho : o + 8 < 2 ^ 32) : (m.write64 (at_ B o) v).read32 (at_ B j) = m.read32 (at_ B j) :=
  read32_write64_apart_q809l m _ _ v (ap_q809l B j 4 o 8 h hj ho)

theorem r32_w128 (v : BitVec 128) (h : j + 4 ≤ o ∨ o + 16 ≤ j) (hj : j + 4 < 2 ^ 32)
    (ho : o + 16 < 2 ^ 32) : (m.write128 (at_ B o) v).read32 (at_ B j) = m.read32 (at_ B j) := by
  unfold Mem.write128
  have e : at_ B o + 8#64 = at_ B (o + 8) := at_add_q809l B o 8
  simp only [e]
  rw [r32_w64 _ B j (o + 8) _ (by omega) hj (by omega), r32_w64 _ B j o _ (by omega) hj (by omega)]

end

theorem r32_w64_lo0 (m : Memory) (a : BitVec 64) : (m.write64 a 0#64).read32 a = 0#32 := by
  unfold Mem.read32 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem r32_w64_hi0 (m : Memory) (a : BitVec 64) : (m.write64 a 0#64).read32 (a + 4#64) = 0#32 := by
  unfold Mem.read32 Mem.write64
  simp (config := { decide := true }) only [BitVec.add_assoc, read8_write8, BitVec.add_right_inj,
    if_true, if_false]

theorem read64_byte (m : Memory) (a : BitVec 64) (i : Nat) (h : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8,
      (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * i) 8
        = [b0, b1, b2, b3, b4, b5, b6, b7][i]'(by simpa using h) := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
        List.getElem_cons_zero, List.getElem_cons_succ]
      repeat' split
      all_goals first
        | omega
        | congr 1; omega
  unfold Mem.read64
  rw [key]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [BitVec.add_zero]

theorem read8_w64_same (m : Memory) (a v : BitVec 64) (i : Nat) (h : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have := read64_byte (m.write64 a v) a i h
  rw [read64_write64_same_q809l] at this
  exact this.symm

/-- A quadword copied by `ldr q`/`str q`. -/
theorem rb_copy16 (m m' : Memory) (a b : BitVec 64) :
    readBytes (m.write128 a (m'.read128 b)) a 16 = readBytes m' b 16 := by
  unfold readBytes
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  unfold Mem.write128 Mem.read128
  have lo : (m'.read64 (b + 8#64) ++ m'.read64 b).extractLsb' 0 64 = m'.read64 b :=
    BitVec.extractLsb'_append_eq_right
  have hi' : (m'.read64 (b + 8#64) ++ m'.read64 b).extractLsb' 64 64 = m'.read64 (b + 8#64) :=
    BitVec.extractLsb'_append_eq_left
  simp only [lo, hi']
  have e8 : ∀ x : BitVec 64, x + 8#64 = at_ x 8 := fun _ => rfl
  by_cases h : i < 8
  · have ho : Off (a + BitVec.ofNat 64 i) (a + 8#64) 8 := by
      have := apart_nat a i 1 8 8 (Or.inl (by omega)) (by omega) (by omega) 0 (by omega)
      simpa using this
    rw [read8_write64_off_q809l _ _ _ _ ho, read8_w64_same _ _ _ _ h, read64_byte _ _ _ h]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
    have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 (8 + j) = x + 8#64 + BitVec.ofNat 64 j := fun x => by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e a, e b, read8_w64_same _ _ _ _ (by omega), read64_byte _ _ _ (by omega)]

/-! ## Word values -/

theorem toNat_extr (a b : BitVec 32) (n : Nat) (h : n < 32) :
    (((a ++ b) >>> n).truncate 32).toNat = (b.toNat / 2 ^ n + a.toNat * 2 ^ (32 - n)) % 2 ^ 32 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    toNat_append', Nat.shiftRight_eq_div_pow]
  have e : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
  congr 1
  rw [Nat.add_comm, e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.mul_comm (2 ^ (32 - n))]

theorem toNat_and_m26 (x : BitVec 32) : (x &&& 0x3ffffff#32).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 26

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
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

theorem ne_ra {ra pc : BitVec 64} (h : ra.toNat < 0x1006000) (hp : 0x1006000 ≤ pc.toNat) : pc ≠ ra := by
  intro e; rw [e] at hp; omega

theorem returnSites_init : returnSites polyInitAddr = [0x1003d7c#64, 0x100443c#64] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem setval {i : Instr} {s : State} {E : State} {V : Vw} {d : BitVec 5} {x y : BitVec 64}
    {pc : BitVec 64} (h : execInstPure i s = mk E (setR V d x) pc) (e : x = y) :
    execInstPure i s = mk E (setR V d y) pc := e ▸ h

theorem init_ct (k : State → State) :
    PlainCall (kernelProgram k) polyInitAddr pInitShape
      (fun p _ => BufDisjoint (stBuf p.arg.q) (p.arg.x, 32))
      (fun p s₀ => plainSecOut p.sec p.stackLo (pInitShape p) (fun _ => False) s₀)
      (fun p s₀ s => Rep p.arg.q (readBytes s.mem p.arg.q 512) (readBytes s₀.mem p.arg.x 32) []) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, hpre1, hdis⟩ := h1
  obtain ⟨hdit2, -, -, hpre2, -⟩ := h2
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
  have hpc : ∀ b, (E b).pc = 0x100621c#64 :=
    @both (fun s => s.pc = 0x100621c#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have pre : ∀ b, PlainPre p.sec p.stackLo (pInitShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (pInitShape p) s) hpre1 hpre2
  have hR : Run E E := ⟨hrun, hdit⟩
  obtain ⟨ra, hrad⟩ : ∃ ra, ra = s1.regs.read 30 := ⟨_, rfl⟩
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = ra :=
    @both (fun s => s.regs.read 30 = ra) hrad.symm (by rw [h30]; exact hrad.symm)
  have ralt : ra.toNat < 0x1006000 := by
    rw [← hrad, returnSites_init] at hra1
    rcases List.mem_cons.mp hra1 with h | h
    · rw [h]; decide
    · rw [List.mem_singleton.mp h]; decide
  have hraNe : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (E b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact ne_ra ralt h
  obtain ⟨q, hq⟩ : ∃ q, q = p.arg.q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = p.arg.x := ⟨_, rfl⟩
  have x0 : ∀ b, (E b).regs.regs 0#5 = q := fun b => by
    rw [hq]; exact (pre b).1.1 0 (by simp [pInitShape]) (by omega)
  have x1 : ∀ b, (E b).regs.regs 1#5 = K := fun b => by
    rw [hK]; exact (pre b).1.1 1 (by simp [pInitShape]) (by omega)
  have bq : q.toNat + 512 < 2 ^ 64 ∨ q.toNat + 512 = 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    have := (h (stBuf p.arg.q) (by simp [pInitShape, stBuf])).2
    simp only [stBuf] at this
    rw [hq]; omega
  have bK : K.toNat + 32 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    have := (h (p.arg.x, 32) (by simp [pInitShape])).2
    rw [hK]; exact this
  have bq' : q.toNat + 512 ≤ 2 ^ 64 := by omega
  have inr : ∀ (a : BitVec 64) (n j : Nat), a.toNat + n ≤ 2 ^ 64 → j < n →
      InRange a n (a + BitVec.ofNat 64 j) := by
    intro a n j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + n
    have := a.isLt
    rw [toNat_add_of_q809l a j (by omega)]
    omega
  have rwq : ∀ b x, InRange q 512 x → IsRw (E b).mem x := fun b x hx => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h (stBuf p.arg.q) (by simp [pInitShape]) x (by rw [← hq] ; exact hx)
  have rdK : ∀ b j, j < 32 → IsReadable (E b).mem (K + BitVec.ofNat 64 j) := fun b j hj => by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
    exact h (p.arg.x, 32) (by simp [pInitShape]) _ (by rw [← hK]; exact inr K 32 j bK hj)
  have notA : ∀ j, j < 32 → ¬ InRange q 512 (K + BitVec.ofNat 64 j) := fun j hj h => by
    refine hdis _ (by rw [← hq]; exact h) ?_
    rw [← hK]; exact inr K 32 j bK hj
  -- the aligned struct
  obtain ⟨o, ho⟩ : ∃ o, o = off q := ⟨_, rfl⟩
  have olt : o < 64 := ho ▸ off_lt q
  obtain ⟨B, hB⟩ : ∃ B, B = q + BitVec.ofNat 64 o := ⟨_, rfl⟩
  have hBx : q + (zx (0#32 - lo32 q) &&& 0x000000000000003f#64) = B := by
    rw [hB, ho]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have e : (zx (0#32 - lo32 q) &&& 0x000000000000003f#64).toNat
        = (zx (0#32 - lo32 q)).toNat % 2 ^ 6 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 6
    rw [e, toNat_zx, BitVec.toNat_sub, toNat_lo32]
    unfold off
    simp only [BitVec.toNat_ofNat]
    omega
  have inA : ∀ (c n : Nat), c + n ≤ 96 → InSet (InRange q 512) (at_ B c) n := by
    intro c n h i hi
    have e : at_ B c + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (o + c + i) := by
      rw [hB]; unfold at_
      rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rw [e]
    exact inr q 512 _ bq' (by omega)
  have rwB : ∀ b (c n : Nat), c + n ≤ 96 → RwN (E b).mem (at_ B c) n :=
    fun b c n h i hi => rwq b _ (inA c n h i hi)
  have W64 : ∀ b (m : Memory) (c : Nat) (v : BitVec 64), Wrote (InRange q 512) (E b).mem m →
      c + 8 ≤ 96 → Wrote (InRange q 512) (E b).mem (m.write64 (at_ B c) v) := fun b m c v w h =>
    w.trans_q809l (Wrote.w64_q809l v (inA c 8 h) (w.rwN_q809l (rwB b c 8 h)))
  have W32 : ∀ b (m : Memory) (c : Nat) (v : BitVec 32), Wrote (InRange q 512) (E b).mem m →
      c + 4 ≤ 96 → Wrote (InRange q 512) (E b).mem (m.write32 (at_ B c) v) := fun b m c v w h =>
    w.trans_q809l (Wrote.w32_q809l v (inA c 4 h) (w.rwN_q809l (rwB b c 4 h)))
  have W32' : ∀ b (m : Memory) (c : Nat) (v : BitVec 32), Wrote (InRange q 512) (E b).mem m →
      c + 8 ≤ 96 → Wrote (InRange q 512) (E b).mem (m.write32 (at_ B c + 4#64) v) := fun b m c v w h => by
    rw [show at_ B c + 4#64 = at_ B (c + 4) from at_add_q809l B c 4]
    exact W32 b m (c + 4) v w (by omega)
  have cd : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m → Code m := fun b m w =>
    code_wrote_q809l (code_of_loaded_q809l (hiE b)) w (rwq b)
  have rwm : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m → ∀ c n, c + n ≤ 96 →
      RwN m (at_ B c) n := fun b m w c n h => w.rwN_q809l (rwB b c n h)
  have kread : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m → ∀ c n, c + n ≤ 32 →
      m.canRead (at_ K c) n = true := fun b m w c n h => by
    refine canRead_of n _ (fun i hi => ?_)
    rw [at_add_q809l]
    exact readable_congr (w.perm _) (w.vm _) (rdK b (c + i) (by omega))
  have krd : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m → ∀ c, c < 32 →
      m.read8 (at_ K c) = (E b).mem.read8 (at_ K c) := fun b m w c h => w.rd _ (notA c h)
  have k32 : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m → ∀ c, c + 4 ≤ 32 →
      m.read32 (at_ K c) = (E b).mem.read32 (at_ K c) := fun b m w c h =>
    read32_congr (P := fun a => ¬ InRange q 512 a) (fun a ha => w.rd a ha) _
      (fun i hi => by rw [at_add_q809l]; exact notA _ (by omega))
  have k128 : ∀ b (m : Memory), Wrote (InRange q 512) (E b).mem m →
      m.read128 (at_ K 16) = (E b).mem.read128 (at_ K 16) := fun b m w => by
    unfold Mem.read128
    have r : ∀ c, c + 8 ≤ 32 → m.read64 (at_ K c) = (E b).mem.read64 (at_ K c) := fun c h =>
      read64_congr_q809l (P := fun a => ¬ InRange q 512 a) (fun a ha => w.rd a ha) _
        (fun i hi => by rw [at_add_q809l]; exact notA _ (by omega))
    rw [r 16 (by omega), show at_ K 16 + 8#64 = at_ K 24 from at_add_q809l K 16 8, r 24 (by omega)]
  have goalR : Reach k E E (fun T => ∀ b, Ret (Foot (pInitShape p) p.stackLo (E b).sp) (E b) (T b) ∧
      Rep p.arg.q (readBytes (T b).mem p.arg.q 512) (readBytes (E b).mem p.arg.x 32) []) := by
    have start : (fun b => mk (E b) (ofState (E b)) 0x100621c#64) = E := by
      funext b; rw [← hpc b]; exact mk_ofState _
    have := (?_ : Reach k E (fun b => mk (E b) (ofState (E b)) 0x100621c#64)
      (fun T => ∀ b, Ret (Foot (pInitShape p) p.stackLo (E b).sp) (E b) (T b) ∧
        Rep p.arg.q (readBytes (T b).mem p.arg.q 512) (readBytes (E b).mem p.arg.x 32) []))
    · rwa [start] at this
    -- the key words and the limbs
    obtain ⟨k0, hk0⟩ : ∃ f : Bool → BitVec 32, f = fun b => (E b).mem.read32 (at_ K 0) := ⟨_, rfl⟩
    obtain ⟨k1, hk1⟩ : ∃ f : Bool → BitVec 32, f = fun b => (E b).mem.read32 (at_ K 4) := ⟨_, rfl⟩
    obtain ⟨k2, hk2⟩ : ∃ f : Bool → BitVec 32, f = fun b => (E b).mem.read32 (at_ K 8) := ⟨_, rfl⟩
    obtain ⟨k3, hk3⟩ : ∃ f : Bool → BitVec 32, f = fun b => (E b).mem.read32 (at_ K 12) := ⟨_, rfl⟩
    obtain ⟨r0, hr0⟩ : ∃ f : Bool → BitVec 32, f = fun b => k0 b &&& 0x3ffffff#32 := ⟨_, rfl⟩
    obtain ⟨r1, hr1⟩ : ∃ f : Bool → BitVec 32, f = fun b =>
        (((k1 b ++ k0 b) >>> 26).truncate 32 &&& 0x3ffffff#32) &&& 0xffffff03#32 := ⟨_, rfl⟩
    obtain ⟨r2, hr2⟩ : ∃ f : Bool → BitVec 32, f = fun b =>
        (((k2 b ++ k1 b) >>> 20).truncate 32 &&& 0x3ffffff#32) &&& 0xffffc0ff#32 := ⟨_, rfl⟩
    obtain ⟨r3, hr3⟩ : ∃ f : Bool → BitVec 32, f = fun b =>
        (((k3 b ++ k2 b) >>> 14).truncate 32 &&& 0x3ffffff#32) &&& 0xfff03fff#32 := ⟨_, rfl⟩
    obtain ⟨r4, hr4⟩ : ∃ f : Bool → BitVec 32, f = fun b => (k3 b >>> 8) &&& 0xfffff#32 := ⟨_, rfl⟩
    have m1 : lo32 0x03ffffff03ffffff#64 = 0x3ffffff#32 := by decide
    have m2 : lo32 0xffffff03ffffff03#64 = 0xffffff03#32 := by decide
    have m3 : lo32 0xffffc0ffffffc0ff#64 = 0xffffc0ff#32 := by decide
    have m4 : lo32 0xfff03ffffff03fff#64 = 0xfff03fff#32 := by decide
    obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => (E b).mem.write64 (at_ B 72) 0#64 := ⟨_, rfl⟩
    obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => (M1 b).write64 (at_ B 44) 0#64 := ⟨_, rfl⟩
    obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b =>
        ((M2 b).write32 (at_ B 0) (r0 b)).write32 (at_ B 0 + 4#64) (r1 b) := ⟨_, rfl⟩
    obtain ⟨M4, hM4⟩ : ∃ M : Bool → Memory, M = fun b =>
        ((M3 b).write32 (at_ B 8) (r2 b)).write32 (at_ B 8 + 4#64) (r3 b) := ⟨_, rfl⟩
    obtain ⟨M5, hM5⟩ : ∃ M : Bool → Memory, M = fun b =>
        ((M4 b).write32 (at_ B 16) (r4 b)).write32 (at_ B 16 + 4#64) (r1 b + (r1 b <<< 2)) := ⟨_, rfl⟩
    obtain ⟨M6, hM6⟩ : ∃ M : Bool → Memory, M = fun b =>
        ((M5 b).write32 (at_ B 24) (r2 b + (r2 b <<< 2))).write32 (at_ B 24 + 4#64)
          (r3 b + (r3 b <<< 2)) := ⟨_, rfl⟩
    obtain ⟨M7, hM7⟩ : ∃ M : Bool → Memory, M = fun b =>
        (M6 b).write32 (at_ B 32) (r4 b + (r4 b <<< 2)) := ⟨_, rfl⟩
    obtain ⟨M8, hM8⟩ : ∃ M : Bool → Memory, M = fun b => (M7 b).write64 (at_ B 36) 0#64 := ⟨_, rfl⟩
    obtain ⟨M9, hM9⟩ : ∃ M : Bool → Memory, M = fun b => (M8 b).write32 (at_ B 52) 0#32 := ⟨_, rfl⟩
    obtain ⟨M10, hM10⟩ : ∃ M : Bool → Memory, M = fun b =>
        (M9 b).write128 (at_ B 80) ((E b).mem.read128 (at_ K 16)) := ⟨_, rfl⟩
    have w1 : ∀ b, Wrote (InRange q 512) (E b).mem (M1 b) := fun b => by
      rw [hM1]; exact W64 b _ 72 0#64 (Wrote.refl_q809l _ _) (by omega)
    have w2 : ∀ b, Wrote (InRange q 512) (E b).mem (M2 b) := fun b => by
      rw [hM2]; exact W64 b _ 44 0#64 (w1 b) (by omega)
    have w3 : ∀ b, Wrote (InRange q 512) (E b).mem (M3 b) := fun b => by
      rw [hM3]; exact W32' b _ 0 (r1 b) (W32 b _ 0 (r0 b) (w2 b) (by omega)) (by omega)
    have w4 : ∀ b, Wrote (InRange q 512) (E b).mem (M4 b) := fun b => by
      rw [hM4]; exact W32' b _ 8 (r3 b) (W32 b _ 8 (r2 b) (w3 b) (by omega)) (by omega)
    have w5 : ∀ b, Wrote (InRange q 512) (E b).mem (M5 b) := fun b => by
      rw [hM5]; exact W32' b _ 16 _ (W32 b _ 16 (r4 b) (w4 b) (by omega)) (by omega)
    have w6 : ∀ b, Wrote (InRange q 512) (E b).mem (M6 b) := fun b => by
      rw [hM6]; exact W32' b _ 24 _ (W32 b _ 24 _ (w5 b) (by omega)) (by omega)
    have w7 : ∀ b, Wrote (InRange q 512) (E b).mem (M7 b) := fun b => by
      rw [hM7]; exact W32 b _ 32 _ (w6 b) (by omega)
    have w8 : ∀ b, Wrote (InRange q 512) (E b).mem (M8 b) := fun b => by
      rw [hM8]; exact W64 b _ 36 0#64 (w7 b) (by omega)
    have w9 : ∀ b, Wrote (InRange q 512) (E b).mem (M9 b) := fun b => by
      rw [hM9]; exact W32 b _ 52 0#32 (w8 b) (by omega)
    have w10 : ∀ b, Wrote (InRange q 512) (E b).mem (M10 b) := fun b => by
      rw [hM10]
      unfold Mem.write128
      rw [show at_ B 80 + 8#64 = at_ B 88 from at_add_q809l B 80 8]
      exact W64 b _ 88 _ (W64 b _ 80 _ (w9 b) (by omega)) (by omega)
    have c0 : ∀ b, Code (ofState (E b)).m := fun b => code_of_loaded_q809l (hiE b)
    have w0 : ∀ b, Wrote (InRange q 512) (E b).mem (ofState (E b)).m := fun b => Wrote.refl_q809l _ _
    have a1 : ∀ b, (ofState (E b)).r 1#5 = K := x1
    refine kldpW_q809l hR 0x100621c#64 0x1006220#64 0x521c 8#5 9#5 1#5 0#64 (at_ K 0)
      k0 k1
      (by decide +kernel) c0 (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by rw [a1 b]; rfl)
      (fun b => kread b _ (w0 b) 0 4 (by omega))
      (fun b => by rw [show at_ K 0 + 4#64 = at_ K 4 from at_add_q809l K 0 4]; exact kread b _ (w0 b) 4 4 (by omega))
      (fun b => by rw [hk0]; rfl)
      (fun b => by rw [hk1, show at_ K 0 + 4#64 = at_ K 4 from at_add_q809l K 0 4]; rfl) ?_
    refine kldpW_q809l hR 0x1006220#64 0x1006224#64 0x5220 11#5 12#5 1#5 8#64 (at_ K 8)
      k2 k3
      (by decide +kernel) c0 (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x1]
        try rfl)
      (fun b => kread b _ (w0 b) 8 4 (by omega))
      (fun b => by rw [show at_ K 8 + 4#64 = at_ K 12 from at_add_q809l K 8 4]; exact kread b _ (w0 b) 12 4 (by omega))
      (fun b => by rw [hk2]; rfl)
      (fun b => by rw [hk3, show at_ K 8 + 4#64 = at_ K 12 from at_add_q809l K 8 4]; rfl) ?_
    refine kpure_q809l hR _ 0x1006224#64 0x1006228#64 0x5224 _ (by decide +kernel : decode (word 0x5224) =
        some (.addSubShift .W32 .SUB (.gpr 10#5) .xzr (.gpr 0#5) .LSL 0)) c0 (hraNe _ (by decide))
      (fun b => ex_neg32 (E b) _ _ _ 10#5 0#5 rfl rfl rfl) ?_
    refine kpure_q809l hR _ 0x1006228#64 0x100622c#64 0x5228 _ (by decide +kernel : decode (word 0x5228) =
        some (.extr .W32 (.gpr 13#5) (.gpr 9#5) (.gpr 8#5) 26)) c0 (hraNe _ (by decide))
      (fun b => ex_extr32 (E b) _ _ _ 13#5 9#5 8#5 rfl rfl rfl rfl 26 _ rfl) ?_
    refine kpure_q809l hR _ 0x100622c#64 0x1006230#64 0x522c _ (by decide +kernel : decode (word 0x522c) =
        some (.logicalImm .W64 .AND (.gpr 10#5) (.gpr 10#5) 0x000000000000003f#64)) c0 (hraNe _ (by decide))
      (fun b => ex_andi64 (E b) _ _ _ 10#5 10#5 rfl rfl rfl _) ?_
    refine kpure_q809l hR _ 0x1006230#64 0x1006234#64 0x5230 _ (by decide +kernel : decode (word 0x5230) =
        some (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64)) c0 (hraNe _ (by decide))
      (fun b => setval (ex_andi32 (E b) _ _ _ 8#5 8#5 rfl rfl rfl _) (y := zx (r0 b))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4])) ?_
    refine kpure_q809l hR _ 0x1006234#64 0x1006238#64 0x5234 _ (by decide +kernel : decode (word 0x5234) =
        some (.extr .W32 (.gpr 9#5) (.gpr 11#5) (.gpr 9#5) 20)) c0 (hraNe _ (by decide))
      (fun b => ex_extr32 (E b) _ _ _ 9#5 11#5 9#5 rfl rfl rfl rfl 20 _ rfl) ?_
    refine kpure_q809l hR _ 0x1006238#64 0x100623c#64 0x5238 _ (by decide +kernel : decode (word 0x5238) =
        some (.extr .W32 (.gpr 11#5) (.gpr 12#5) (.gpr 11#5) 14)) c0 (hraNe _ (by decide))
      (fun b => ex_extr32 (E b) _ _ _ 11#5 12#5 11#5 rfl rfl rfl rfl 14 _ rfl) ?_
    refine kpure_q809l hR _ 0x100623c#64 0x1006240#64 0x523c _ (by decide +kernel : decode (word 0x523c) =
        some (.addSubShift .W64 .ADD (.gpr 10#5) (.gpr 0#5) (.gpr 10#5) .LSL 0)) c0 (hraNe _ (by decide))
      (fun b => setval (ex_add64 (E b) _ _ _ 10#5 0#5 10#5 rfl rfl rfl rfl) (y := B)
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4]; exact hBx)) ?_
    refine kpure_q809l hR _ 0x1006240#64 0x1006244#64 0x5240 _ (by decide +kernel : decode (word 0x5240) =
        some (.logicalImm .W32 .AND (.gpr 13#5) (.gpr 13#5) 0x03ffffff03ffffff#64)) c0 (hraNe _ (by decide))
      (fun b => ex_andi32 (E b) _ _ _ 13#5 13#5 rfl rfl rfl _) ?_
    -- str xzr, [x10, #72]
    refine kstr_q809l hR 0x1006244#64 0x1006248#64 0x5244 .X64 .xzr 10#5 72#64 (at_ B 72) _ (Or.inl rfl)
      (fun _ => 0#64) M1 (by decide +kernel) c0 (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try rfl)
      (fun _ => rfl) (fun b => rwm b _ (w0 b) 72 8 (by omega)) (fun b => congrFun hM1 b) ?_
    refine kpure_q809l hR _ 0x1006248#64 0x100624c#64 0x5248 _ (by decide +kernel : decode (word 0x5248) =
        some (.logicalImm .W32 .AND (.gpr 13#5) (.gpr 13#5) 0xffffff03ffffff03#64)) (fun b => cd b _ (w1 b)) (hraNe _ (by decide))
      (fun b => setval (ex_andi32 (E b) _ _ _ 13#5 13#5 rfl rfl rfl _) (y := zx (r1 b))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4])) ?_
    refine kpure_q809l hR _ 0x100624c#64 0x1006250#64 0x524c _ (by decide +kernel : decode (word 0x524c) =
        some (.logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x03ffffff03ffffff#64)) (fun b => cd b _ (w1 b)) (hraNe _ (by decide))
      (fun b => ex_andi32 (E b) _ _ _ 9#5 9#5 rfl rfl rfl _) ?_
    refine kstr_q809l hR 0x1006250#64 0x1006254#64 0x5250 .X64 .xzr 10#5 44#64 (at_ B 44) _ (Or.inr rfl)
      (fun _ => 0#64) M2 (by decide +kernel) (fun b => cd b _ (w1 b)) (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try rfl)
      (fun _ => rfl) (fun b => rwm b _ (w1 b) 44 8 (by omega)) (fun b => congrFun hM2 b) ?_
    refine kstpW_q809l hR 0x1006254#64 0x1006258#64 0x5254 8#5 13#5 10#5 0#64 (at_ B 0) r0 r1 M3
      (by decide +kernel) (fun b => cd b _ (w2 b)) (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => rwm b _ (w2 b) 0 4 (by omega))
      (fun b => by
        rw [show at_ B 0 + 4#64 = at_ B 4 from at_add_q809l B 0 4]; exact rwm b _ (w2 b) 4 4 (by omega))
      (fun b => congrFun hM3 b) ?_
    refine kpure_q809l hR _ 0x1006258#64 0x100625c#64 0x5258 _ (by decide +kernel : decode (word 0x5258) =
        some (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 11#5) 0x03ffffff03ffffff#64)) (fun b => cd b _ (w3 b)) (hraNe _ (by decide))
      (fun b => ex_andi32 (E b) _ _ _ 8#5 11#5 rfl rfl rfl _) ?_
    have ubfx : ∀ (d : BitVec 64) (s : BitVec 32),
        lo32 (evalBitfield .W32 .UBFM d (zx s) 8 27) = (s >>> 8) &&& 0xfffff#32 := by
      intro d s
      have : evalBitfield .W32 .UBFM d (zx s) 8 27 = zx ((s >>> 8) &&& 0xfffff#32) := by
        show zx (lo32 (zx (lo32 (zx s)) >>> (8 % 32) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (27 % 32 - 8 % 32 + 1) - 1))) = _
        refine congrArg zx ?_
        apply BitVec.eq_of_toNat_eq
        rw [lo32_zx_q809l, toNat_lo32, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight,
          BitVec.toNat_ushiftRight, toNat_zx, BitVec.toNat_ofNat]
        have e1 : Nat.shiftLeft 1 (27 % 32 - 8 % 32 + 1) - 1 = 2 ^ 20 - 1 := by decide
        have e2 : (0xfffff#32).toNat = 2 ^ 20 - 1 := by decide
        rw [e1, e2, Nat.mod_eq_of_lt (show 2 ^ 20 - 1 < 2 ^ 64 by decide),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [this, lo32_zx_q809l]
    refine kpure_q809l hR _ 0x100625c#64 0x1006260#64 0x525c _ (by decide +kernel : decode (word 0x525c) =
        some (.bitfield .W32 .UBFM (.gpr 11#5) (.gpr 12#5) 8 27)) (fun b => cd b _ (w3 b)) (hraNe _ (by decide))
      (fun b => setval (ex_ubfx32 (E b) _ _ _ 11#5 12#5 rfl rfl rfl 8 27 _ (ubfx _ _)) (y := zx (r4 b))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4])) ?_
    refine kpure_q809l hR _ 0x1006260#64 0x1006264#64 0x5260 _ (by decide +kernel : decode (word 0x5260) =
        some (.addSubShift .W32 .ADD (.gpr 12#5) (.gpr 13#5) (.gpr 13#5) .LSL 2)) (fun b => cd b _ (w3 b)) (hraNe _ (by decide))
      (fun b => setval (ex_add32 (E b) _ _ _ 12#5 13#5 13#5 rfl rfl rfl rfl 2 _ rfl) (y := zx (r1 b + (r1 b <<< 2)))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l])) ?_
    refine kpure_q809l hR _ 0x1006264#64 0x1006268#64 0x5264 _ (by decide +kernel : decode (word 0x5264) =
        some (.logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0xffffc0ffffffc0ff#64)) (fun b => cd b _ (w3 b)) (hraNe _ (by decide))
      (fun b => setval (ex_andi32 (E b) _ _ _ 9#5 9#5 rfl rfl rfl _) (y := zx (r2 b))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4])) ?_
    refine kpure_q809l hR _ 0x1006268#64 0x100626c#64 0x5268 _ (by decide +kernel : decode (word 0x5268) =
        some (.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0xfff03ffffff03fff#64)) (fun b => cd b _ (w3 b)) (hraNe _ (by decide))
      (fun b => setval (ex_andi32 (E b) _ _ _ 8#5 8#5 rfl rfl rfl _) (y := zx (r3 b))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, m1, m2, m3, m4, x0, hr0, hr1, hr2, hr3, hr4])) ?_
    -- stp w9, w8, [x10, #8]
    refine kstpW_q809l hR 0x100626c#64 0x1006270#64 0x526c 9#5 8#5 10#5 8#64 (at_ B 8) r2 r3 M4
      (by decide +kernel) (fun b => cd b _ (w3 b)) (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => rwm b _ (w3 b) 8 4 (by omega))
      (fun b => by
        rw [show at_ B 8 + 4#64 = at_ B 12 from at_add_q809l B 8 4]; exact rwm b _ (w3 b) 12 4 (by omega))
      (fun b => congrFun hM4 b) ?_
    refine kpure_q809l hR _ 0x1006270#64 0x1006274#64 0x5270 _ (by decide +kernel : decode (word 0x5270) =
        some (.addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 9#5) .LSL 2)) (fun b => cd b _ (w4 b)) (hraNe _ (by decide))
      (fun b => setval (ex_add32 (E b) _ _ _ 9#5 9#5 9#5 rfl rfl rfl rfl 2 _ rfl) (y := zx (r2 b + (r2 b <<< 2)))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l])) ?_
    refine kpure_q809l hR _ 0x1006274#64 0x1006278#64 0x5274 _ (by decide +kernel : decode (word 0x5274) =
        some (.addSubShift .W32 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .LSL 2)) (fun b => cd b _ (w4 b)) (hraNe _ (by decide))
      (fun b => setval (ex_add32 (E b) _ _ _ 8#5 8#5 8#5 rfl rfl rfl rfl 2 _ rfl) (y := zx (r3 b + (r3 b <<< 2)))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l])) ?_
    refine kstpW_q809l hR 0x1006278#64 0x100627c#64 0x5278 11#5 12#5 10#5 16#64 (at_ B 16) r4
      (fun b => r1 b + (r1 b <<< 2)) M5
      (by decide +kernel) (fun b => cd b _ (w4 b)) (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l, hr4, hk3])
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => rwm b _ (w4 b) 16 4 (by omega))
      (fun b => by
        rw [show at_ B 16 + 4#64 = at_ B 20 from at_add_q809l B 16 4]; exact rwm b _ (w4 b) 20 4 (by omega))
      (fun b => congrFun hM5 b) ?_
    refine kpure_q809l hR _ 0x100627c#64 0x1006280#64 0x527c _ (by decide +kernel : decode (word 0x527c) =
        some (.addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 11#5) .LSL 2)) (fun b => cd b _ (w5 b)) (hraNe _ (by decide))
      (fun b => setval (ex_add32 (E b) _ _ _ 11#5 11#5 11#5 rfl rfl rfl rfl 2 _ rfl) (y := zx (r4 b + (r4 b <<< 2)))
        (by simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l])) ?_
    refine kstpW_q809l hR 0x1006280#64 0x1006284#64 0x5280 9#5 8#5 10#5 24#64 (at_ B 24)
      (fun b => r2 b + (r2 b <<< 2)) (fun b => r3 b + (r3 b <<< 2)) M6
      (by decide +kernel) (fun b => cd b _ (w5 b)) (hraNe _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, lo32_zx_q809l, x0, x1, hBx])
      (fun b => rwm b _ (w5 b) 24 4 (by omega))
      (fun b => by
        rw [show at_ B 24 + 4#64 = at_ B 28 from at_add_q809l B 24 4]; exact rwm b _ (w5 b) 28 4 (by omega))
      (fun b => congrFun hM6 b) ?_
    refine kstr_q809l hR 0x1006284#64 0x1006288#64 0x5284 .W32 (.gpr 11#5) 10#5 32#64 (at_ B 32) _ (Or.inl rfl)
      (fun b => zx (r4 b + (r4 b <<< 2))) M7 (by decide +kernel) (fun b => cd b _ (w6 b))
      (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => by
        rw [show ∀ (E : State) (V : Vw) (pc : BitVec 64), (mk E V pc).readReg64 (.gpr 11#5) = V.r 11#5
          from fun _ _ _ => rfl]
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, if_true, if_false, lo32_zx_q809l, hr4, hk3]
        try rfl)
      (fun b => rwm b _ (w6 b) 32 4 (by omega))
      (fun b => (congrFun hM7 b).trans (by
        show _ = Mem.write32 (M6 b) (at_ B 32) (lo32 (zx (r4 b + (r4 b <<< 2))))
        rw [lo32_zx_q809l])) ?_
    refine kstr_q809l hR 0x1006288#64 0x100628c#64 0x5288 .X64 .xzr 10#5 36#64 (at_ B 36) _ (Or.inr rfl)
      (fun _ => 0#64) M8 (by decide +kernel) (fun b => cd b _ (w7 b)) (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try rfl)
      (fun _ => rfl) (fun b => rwm b _ (w7 b) 36 8 (by omega)) (fun b => congrFun hM8 b) ?_
    refine kstr_q809l hR 0x100628c#64 0x1006290#64 0x528c .W32 .xzr 10#5 52#64 (at_ B 52) _ (Or.inl rfl)
      (fun _ => 0#64) M9 (by decide +kernel) (fun b => cd b _ (w8 b)) (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try rfl)
      (fun _ => rfl) (fun b => rwm b _ (w8 b) 52 4 (by omega))
      (fun b => congrFun hM9 b) ?_
    refine kldrQ hR 0x1006290#64 0x1006294#64 0x5290 0#5 1#5 16#64 (at_ K 16)
      (fun b => (E b).mem.read128 (at_ K 16)) (by decide +kernel) (fun b => cd b _ (w9 b))
      (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1]
        try rfl)
      (fun b => kread b _ (w9 b) 16 16 (by omega))
      (fun b => k128 b _ (w9 b)) ?_
    refine kstrQ hR 0x1006294#64 0x1006298#64 0x5294 0#5 10#5 80#64 (at_ B 80) M10
      (by decide +kernel) (fun b => cd b _ (w9 b)) (hraNe _ (by decide)) rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false, x0, x1, hBx]
        try (unfold at_; rfl))
      (fun b => rwm b _ (w9 b) 80 16 (by omega))
      (fun b => congrFun hM10 b) ?_
    refine kpure_q809l hR _ 0x1006298#64 ra 0x5298 _ (by decide +kernel : decode (word 0x5298) =
        some (.ret (.gpr 30#5))) (fun b => cd b _ (w10 b)) (hraNe _ (by decide))
      (fun b => (ex_ret_q809l (E b) _ _ 30#5 rfl).trans (congrArg (mk (E b) _) (by
        simp (config := { decide := true }) only [setR_r, setM_r, setVr_r, set, ofState, if_true, if_false]
        exact hra b))) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨hrun b, (hra b).symm, rfl⟩) (fun b => ?_)
    have wf := w10 b
    refine ⟨⟨(hra b).symm, fun i hi => ?_, rfl, fun i h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      wf.mono (fun x hx => Or.inl ⟨stBuf p.arg.q, by simp [pInitShape], by rw [← hq]; exact hx⟩)⟩, ?_⟩
    · have n : ∀ c : BitVec 5, c.toNat ≤ 18 → i ≠ c := fun c h e => by rw [e] at hi; omega
      simp only [mk, RegFile.read, setR_r, setM_r, setVr_r, set, if_neg (n 8#5 (by decide)), if_neg (n 9#5 (by decide)),
        if_neg (n 10#5 (by decide)), if_neg (n 11#5 (by decide)), if_neg (n 12#5 (by decide)),
        if_neg (n 13#5 (by decide))]
      rfl
    · have n : i ≠ 0#5 := fun e => by rw [e] at h1; exact absurd h1 (by decide)
      simp only [mk, VRegFile.read, setM, setVr, setR, if_neg n]
      rfl
    · -- the representation
      generalize hm : (mk (E b) _ ra).mem = mf
      have hmf : mf = (((((((((((((((E b).mem.write64 (at_ B 72) 0#64).write64 (at_ B 44) 0#64).write32 (at_ B 0) (r0 b)).write32
          (at_ B 0 + 4#64) (r1 b)).write32 (at_ B 8) (r2 b)).write32 (at_ B 8 + 4#64) (r3 b)).write32
          (at_ B 16) (r4 b)).write32 (at_ B 16 + 4#64) (r1 b + (r1 b <<< 2))).write32 (at_ B 24)
          (r2 b + (r2 b <<< 2))).write32 (at_ B 24 + 4#64) (r3 b + (r3 b <<< 2))).write32 (at_ B 32)
          (r4 b + (r4 b <<< 2))).write64 (at_ B 36) 0#64).write32 (at_ B 52) 0#32).write128 (at_ B 80)
          ((E b).mem.read128 (at_ K 16))) := by
        rw [← hm]
        show M10 b = _
        simp only [hM10, hM9, hM8, hM7, hM6, hM5, hM4, hM3, hM2, hM1]
      have e4 : ∀ c, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
      simp only [e4, Nat.reduceAdd] at hmf
      have rd : ∀ c, c + 4 ≤ 80 → mf.read32 (at_ B c) = (((((((((((((((E b).mem.write64 (at_ B 72) 0#64).write64 (at_ B 44) 0#64).write32 (at_ B 0) (r0 b)).write32
          (at_ B 4) (r1 b)).write32 (at_ B 8) (r2 b)).write32 (at_ B 12) (r3 b)).write32
          (at_ B 16) (r4 b)).write32 (at_ B 20) (r1 b + (r1 b <<< 2))).write32 (at_ B 24)
          (r2 b + (r2 b <<< 2))).write32 (at_ B 28) (r3 b + (r3 b <<< 2))).write32 (at_ B 32)
          (r4 b + (r4 b <<< 2))).write64 (at_ B 36) 0#64).write32 (at_ B 52) 0#32)).read32 (at_ B c) := by
        intro c hc
        rw [hmf, r32_w128 _ _ _ _ _ (by omega) (by omega) (by omega)]
      have v0 : mf.read32 (at_ B 0) = r0 b := by
        rw [rd 0 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v4 : mf.read32 (at_ B 4) = r1 b := by
        rw [rd 4 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v8 : mf.read32 (at_ B 8) = r2 b := by
        rw [rd 8 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v12 : mf.read32 (at_ B 12) = r3 b := by
        rw [rd 12 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v16 : mf.read32 (at_ B 16) = r4 b := by
        rw [rd 16 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v20 : mf.read32 (at_ B 20) = r1 b + (r1 b <<< 2) := by
        rw [rd 20 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v24 : mf.read32 (at_ B 24) = r2 b + (r2 b <<< 2) := by
        rw [rd 24 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v28 : mf.read32 (at_ B 28) = r3 b + (r3 b <<< 2) := by
        rw [rd 28 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have v32 : mf.read32 (at_ B 32) = r4 b + (r4 b <<< 2) := by
        rw [rd 32 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, read32_write32_same_q809l]
      have h36 : mf.read32 (at_ B 36) = 0#32 := by
        rw [rd 36 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64_lo0]
      have h40 : mf.read32 (at_ B 40) = 0#32 := by
        rw [rd 40 (by omega), ← show at_ B 36 + 4#64 = at_ B 40 from e4 36]
        rw [show at_ B 36 + 4#64 = at_ B 40 from e4 36,
          r32_w32 _ _ _ _ _ (by omega) (by omega) (by omega),
          ← show at_ B 36 + 4#64 = at_ B 40 from e4 36, r32_w64_hi0]
      have h44 : mf.read32 (at_ B 44) = 0#32 := by
        rw [rd 44 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, r32_w64_lo0]
      have h48 : mf.read32 (at_ B 48) = 0#32 := by
        rw [rd 48 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64]
        rw [← show at_ B 44 + 4#64 = at_ B 48 from e4 44, r32_w64_hi0]
      have h52 : mf.read32 (at_ B 52) = 0#32 := by
        rw [rd 52 (by omega), read32_write32_same_q809l]
      have h72 : mf.read32 (at_ B 72) = 0#32 := by
        rw [rd 72 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64, r32_w64_lo0]
      have h76 : mf.read32 (at_ B 76) = 0#32 := by
        rw [rd 76 (by omega)]
        simp (disch := omega) only [r32_w32, r32_w64]
        rw [← show at_ B 72 + 4#64 = at_ B 76 from e4 72, r32_w64_hi0]
      have tail : readBytes mf (at_ B 80) 16 = readBytes (E b).mem (at_ K 16) 16 := by
        rw [hmf]
        exact rb_copy16 _ _ _ _
      -- the limbs as numbers
      have n0 : (r0 b).toNat = iR0 (k0 b).toNat := by
        simp only [hr0]; exact toNat_and_m26 _
      have n1 : (r1 b).toNat = iR1 (k0 b).toNat (k1 b).toNat := by
        simp only [hr1, iR1]
        rw [BitVec.toNat_and, toNat_and_m26, toNat_extr _ _ _ (by omega),
          Nat.mod_mod_of_dvd _ (show 2 ^ 26 ∣ 2 ^ 32 by decide)]
        rfl
      have n2 : (r2 b).toNat = iR2 (k1 b).toNat (k2 b).toNat := by
        simp only [hr2, iR2]
        rw [BitVec.toNat_and, toNat_and_m26, toNat_extr _ _ _ (by omega),
          Nat.mod_mod_of_dvd _ (show 2 ^ 26 ∣ 2 ^ 32 by decide)]
        rfl
      have n3 : (r3 b).toNat = iR3 (k2 b).toNat (k3 b).toNat := by
        simp only [hr3, iR3]
        rw [BitVec.toNat_and, toNat_and_m26, toNat_extr _ _ _ (by omega),
          Nat.mod_mod_of_dvd _ (show 2 ^ 26 ∣ 2 ^ 32 by decide)]
        rfl
      have n4 : (r4 b).toNat = iR4 (k3 b).toNat := by
        simp only [hr4, iR4]
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.and_two_pow_sub_one_eq_mod _ 20
      obtain ⟨l0, l1, l2, l3, l4, lv⟩ := init_limbs (k0 b).toNat (k1 b).toNat (k2 b).toNat (k3 b).toNat
        (k0 b).isLt (k1 b).isLt (k2 b).isLt (k3 b).isLt
      have five : ∀ x : BitVec 32, x.toNat ≤ 0x3ffffff → (x + (x <<< 2)).toNat = 5 * x.toNat := by
        intro x hx
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega
      rw [← hq, ← hK]
      generalize hS : (readBytes mf q 512).drop (off q) = S
      have su : ∀ c, c + 4 ≤ 96 → u32At S c = (mf.read32 (at_ B c)).toNat := by
        intro c hc
        rw [← hS, ← ho, u32_rb _ _ _ _ (by omega)]
        unfold at_
        rw [hB, BitVec.ofNat_add, BitVec.add_assoc]
      have ss : ∀ i n, i + n ≤ 96 → (S.drop i).take n = readBytes mf (at_ B i) n := by
        intro i n h
        rw [← hS, ← ho, List.drop_drop, slice_rb _ _ _ _ _ (by omega)]
        unfold at_
        rw [hB, BitVec.ofNat_add, BitVec.add_assoc]
      have Slen : S.length = 512 - o := by rw [← hS, List.length_drop, len_rb, ho]
      have take4 : (readBytes (E b).mem K 32).take 16 = readBytes (E b).mem K 16 := by
        have := slice_rb (E b).mem K 32 0 16 (by omega)
        simpa using this
      have drop16 : (readBytes (E b).mem K 32).drop 16 = readBytes (E b).mem (at_ K 16) 16 := by
        have := slice_rb (E b).mem K 32 16 16 (by omega)
        rwa [List.take_of_length_le (by simp [len_rb])] at this
      have R : leBytesToNum ((readBytes (E b).mem K 32).take 16) =
          (k0 b).toNat + 2 ^ 32 * (k1 b).toNat + 2 ^ 64 * (k2 b).toNat + 2 ^ 96 * (k3 b).toNat := by
        rw [take4, le_rb16]
        simp only [hk0, hk1, hk2, hk3]
        have : at_ K 0 = K := BitVec.add_zero _
        rw [this]
        rfl
      have rl : ∀ i, i < 5 → rLimb S i = [iR0 (k0 b).toNat, iR1 (k0 b).toNat (k1 b).toNat,
          iR2 (k1 b).toNat (k2 b).toNat, iR3 (k2 b).toNat (k3 b).toNat, iR4 (k3 b).toNat][i]! := by
        intro i hi
        unfold rLimb
        rw [su _ (by omega)]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [v0, n0]; rfl
        · rw [v4, n1]; rfl
        · rw [v8, n2]; rfl
        · rw [v12, n3]; rfl
        · rw [v16, n4]; rfl
      have hh : ∀ i, i < 5 → hLimb S i = 0 := by
        intro i hi
        unfold hLimb
        rw [su _ (by omega)]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [h36]; rfl
        · rw [h40]; rfl
        · rw [h44]; rfl
        · rw [h48]; rfl
        · rw [h52]; rfl
      have R0 : rLimb S 0 = iR0 (k0 b).toNat := rl 0 (by omega)
      have R1 : rLimb S 1 = iR1 (k0 b).toNat (k1 b).toNat := rl 1 (by omega)
      have R2 : rLimb S 2 = iR2 (k1 b).toNat (k2 b).toNat := rl 2 (by omega)
      have R3 : rLimb S 3 = iR3 (k2 b).toNat (k3 b).toNat := rl 3 (by omega)
      have R4 : rLimb S 4 = iR4 (k3 b).toNat := rl 4 (by omega)
      have tr : ∀ i, i ≤ 4 → rLimb (S.take 56) i = rLimb S i := fun i hi => u32_take _ _ _ (by omega)
      have ts : ∀ i, i ≤ 4 → sLimb (S.take 56) i = sLimb S i := fun i hi => u32_take _ _ _ (by omega)
      have th : ∀ i, i ≤ 4 → hLimb (S.take 56) i = hLimb S i := fun i hi => u32_take _ _ _ (by omega)
      refine ⟨len_rb _ _ _, len_rb _ _ _, ?_⟩
      simp only [hS, List.length_nil, Nat.zero_div, Nat.zero_mul, Nat.zero_mod, List.take_zero,
        List.drop_nil]
      refine ⟨?_, ?_, ?_, trivial, ?_, ?_⟩
      · refine ⟨by rw [List.length_take, Slen]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [tr 0 (by omega), R0]; exact l0
        · rw [tr 1 (by omega), R1]; exact l1
        · rw [tr 2 (by omega), R2]; exact l2
        · rw [tr 3 (by omega), R3]; exact l3
        · rw [tr 4 (by omega), R4]; exact l4
        · intro i h1 h4
          rw [ts i h4, tr i h4]
          unfold sLimb
          rw [su _ (by omega)]
          rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
          · show (mf.read32 (at_ B 20)).toNat = _
            rw [v20, five _ (by rw [n1]; omega), n1, R1]
          · show (mf.read32 (at_ B 24)).toNat = _
            rw [v24, five _ (by rw [n2]; omega), n2, R2]
          · show (mf.read32 (at_ B 28)).toNat = _
            rw [v28, five _ (by rw [n3]; omega), n3, R3]
          · show (mf.read32 (at_ B 32)).toNat = _
            rw [v32, five _ (by rw [n4]; omega), n4, R4]
        · rw [th 0 (by omega), hh 0 (by omega)]; norm_num
        · intro i _ h4
          rw [th i h4, hh i (by omega)]; norm_num
      · unfold limbVal
        rw [R0, R1, R2, R3, R4, R]
        exact lv
      · rw [ss 72 8 (by omega), le_rb8, show at_ B 72 + 4#64 = at_ B 76 from e4 72, h72, h76]
        rfl
      · rw [ss 80 16 (by omega), tail, drop16]
      · unfold limbVal
        rw [hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 4 (by omega)]
        rfl
  exact (by rw [← E1, ← E2]; exact leaf_finish (extra := fun b s => Rep p.arg.q (readBytes s.mem p.arg.q 512)
    (readBytes (E b).mem p.arg.x 32) []) hlowE hiE hrun pre goalR)

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyArithM
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

/-- `A * R ≡ limbVal (new limbs) (mod 2^130 - 5)` when `s_i = 5 r_i`. -/
theorem mul_mod (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    (oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) +
      2 ^ 26 * (tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 52 * (tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 78 * (tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 104 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26)) %
        p1305 =
    ((a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) *
      (r0 + 2 ^ 26 * r1 + 2 ^ 52 * r2 + 2 ^ 78 * r3 + 2 ^ 104 * r4)) % p1305 := by
  -- the carry chain: new limbs + 2^130 c = D + 5 c
  generalize hD0 : dd0 a0 a1 a2 a3 a4 r0 (5 * r1) (5 * r2) (5 * r3) (5 * r4) = D0
  generalize hD1 : dd1 a0 a1 a2 a3 a4 r0 r1 (5 * r2) (5 * r3) (5 * r4) = D1
  generalize hD2 : dd2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r3) (5 * r4) = D2
  generalize hD3 : dd3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r4) = D3
  generalize hD4 : dd4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 = D4
  have hc : oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) +
      2 ^ 26 * (tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 52 * (tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 78 * (tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 104 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      p1305 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) / 2 ^ 26) =
      D0 + 2 ^ 26 * D1 + 2 ^ 52 * D2 + 2 ^ 78 * D3 + 2 ^ 104 * D4 := by
    simp only [oh0, tt4, tt3, tt2, tt1, hD0, hD1, hD2, hD3, hD4, p1305]
    omega
  -- the product: A * R = D + p * E
  have hp : (a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) *
      (r0 + 2 ^ 26 * r1 + 2 ^ 52 * r2 + 2 ^ 78 * r3 + 2 ^ 104 * r4) =
      D0 + 2 ^ 26 * D1 + 2 ^ 52 * D2 + 2 ^ 78 * D3 + 2 ^ 104 * D4 +
      p1305 * (a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1 + 2 ^ 26 * (a2 * r4 + a3 * r3 + a4 * r2) +
        2 ^ 52 * (a3 * r4 + a4 * r3) + 2 ^ 78 * (a4 * r4)) := by
    subst hD0 hD1 hD2 hD3 hD4
    simp only [dd0, dd1, dd2, dd3, dd4, p1305]
    have : (2 : Nat) ^ 130 = (2 ^ 130 - 5) + 5 := by norm_num
    rw [show (2 : Nat) ^ 130 - 5 = 1361129467683753853853498429727072845819 by norm_num]
    ring
  have key : ∀ L c E : Nat, (L + p1305 * c + p1305 * E) % p1305 = L % p1305 := by
    intro L c E; rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left]
  rw [hp, ← hc, key]

/-- The bounds that keep every machine operation exact and preserve `StateOk`. -/
theorem mul_bounds (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat)
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (hr0 : r0 ≤ 0x3ffffff) (hr1 : r1 ≤ 0x3ffff03) (hr2 : r2 ≤ 0x3ffc0ff) (hr3 : r3 ≤ 0x3f03fff)
    (hr4 : r4 ≤ 0x00fffff) :
    dd0 a0 a1 a2 a3 a4 r0 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 64 ∧
    tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 := by
  have m := fun {x y X Y : Nat} (hx : x ≤ X) (hy : y ≤ Y) => Nat.mul_le_mul hx hy
  have A0 : a0 ≤ 2818572288 + 67108863 := by omega
  have A1 : a1 ≤ 134217727 := by omega
  have A2 : a2 ≤ 134217727 := by omega
  have A3 : a3 ≤ 134217727 := by omega
  have A4 : a4 ≤ 100663295 := by omega
  have S1 : 5 * r1 ≤ 5 * 0x3ffff03 := by omega
  have S2 : 5 * r2 ≤ 5 * 0x3ffc0ff := by omega
  have S3 : 5 * r3 ≤ 5 * 0x3f03fff := by omega
  have S4 : 5 * r4 ≤ 5 * 0x00fffff := by omega
  have := m hr0 A0; have := m hr0 A1; have := m hr0 A2; have := m hr0 A3; have := m hr0 A4
  have := m hr1 A0; have := m hr1 A1; have := m hr1 A2; have := m hr1 A3
  have := m hr2 A0; have := m hr2 A1; have := m hr2 A2
  have := m hr3 A0; have := m hr3 A1; have := m hr4 A0
  have := m S4 A1; have := m S4 A2; have := m S4 A3; have := m S4 A4
  have := m S3 A2; have := m S3 A3; have := m S3 A4
  have := m S2 A3; have := m S2 A4; have := m S1 A4
  simp only [oh0, tt4, tt3, tt2, tt1, dd0, dd1, dd2, dd3, dd4]
  omega

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

theorem sem_of {i : Instr} {V W : Vw} {pc : BitVec 64}
    (h : execInstPure i (mk default V 0#64) = mk default W pc) : sem i V = W := by
  unfold sem
  rw [h]
  rfl

theorem zx_ofNat (x : BitVec 32) : zx x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zx, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem lsr_ofNat (n k : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem lo32_ofNat (n : Nat) : lo32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lo32, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ofNat_mask26 (n : Nat) :
    zx (lo32 (BitVec.ofNat 64 n) &&& lo32 0x03ffffff03ffffff#64) = BitVec.ofNat 64 (n % 2 ^ 26) := by
  rw [zx_ofNat, show lo32 0x03ffffff03ffffff#64 = 0x3ffffff#32 from by decide, toNat_and_m26,
    lo32_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (show 2 ^ 26 ∣ 2 ^ 32 by decide)]

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlocks
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

theorem addT_AB {h : L5} (hh : HB h) (t0 t1 t2 t3 : Nat) (h3 : t3 < 2 ^ 32) :
    AB (addT h t0 t1 t2 t3) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [addT] <;> omega

theorem mulL_HB {r a : L5} (hr : RB r) (ha : AB a) : HB (mulL r a) := by
  obtain ⟨-, -, -, -, -, h6⟩ := mul_bounds a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4
    ha.b0 ha.b1 ha.b2 ha.b3 ha.b4 hr.b0 hr.b1 hr.b2 hr.b3 hr.b4
  exact ⟨h6, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide)⟩

theorem iter_HB {r h : L5} (hr : RB r) (hh : HB h) (m : Memory) (p : BitVec 64) :
    ∀ n, HB (iter r m p h n)
  | 0 => hh
  | n + 1 => mulL_HB hr (addT_AB (iter_HB hr hh m p n) _ _ _ _ (BitVec.isLt _))

theorem iter_shift (r h : L5) (m : Memory) (p : BitVec 64) : ∀ n,
    iter r m p h (n + 1) = iter r m (p + 16#64)
      (mulL r (addT h (word4 m p 0 0) (word4 m p 0 1) (word4 m p 0 2) (word4 m p 0 3))) n
  | 0 => rfl
  | n + 1 => by
    rw [iter, iter_shift r h m p n, iter]
    have e : ∀ j, word4 m p (n + 1) j = word4 m (p + 16#64) n j := fun j => by
      unfold word4
      unfold at_
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 16 * (n + 1) + 4 * j = 16 + (16 * n + 4 * j) from by omega]
    simp only [e]

/-! ## Instructions -/

theorem s_orr32 (V : Vw) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    sem (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr m) .LSL 32) V
      = setR V d (V.r n ||| V.r m <<< 32) := by
  refine sem_of (pc := 4#64) ?_
  have s : shiftVal .W64 (V.r m) .LSL 32 = V.r m <<< 32 := rfl
  simp only [execInstPure, execLogicalShift, r64_q809l _ _ _ n hn, r64_q809l _ _ _ m hm, s, evalLogical]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_addlsr32 (V : Vw) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    sem (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR 8) V
      = setR V d (zx (lo32 (V.r n) + lo32 (V.r m) >>> 8)) := by
  refine sem_of (pc := 4#64) ?_
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSR 8 = zx (lo32 (V.r m) >>> 8) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSR 8) = _
    rw [lo32_zx_q809l]; rfl
  simp only [execInstPure, execAddSubShift, r32 default V 0#64 n hn, r32 default V 0#64 m hm, s,
    evalAddSub, Bool.false_eq_true, if_false]
  rw [w32 default V 0#64 4#64 d _ hd rfl]
  show mk default (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) >>> 8))) false).1)))) 4#64 = _
  simp only [lo32_zx_q809l, addc32]

theorem s_ubfx64 (V : Vw) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (r t : Nat) (hr : (r = 26 ∧ t = 51) ∨ (r = 20 ∧ t = 45) ∨ (r = 14 ∧ t = 39)) :
    sem (.bitfield .W64 .UBFM (.gpr d) (.gpr n) r t) V
      = setR V d ((V.r n >>> r) &&& 0x3ffffff#64) := by
  refine sem_of (pc := 4#64) ?_
  have e : ∀ y x : BitVec 64, evalBitfield .W64 .UBFM y x r t = (x >>> r) &&& 0x3ffffff#64 := by
    intro y x
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  simp only [execInstPure, execBitfield, r64_q809l _ _ _ n hn, r64_q809l _ _ _ d hd, e]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem ubfx_val (x r : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x >>> r) &&& 0x3ffffff#64 = BitVec.ofNat 64 (x / 2 ^ r % 2 ^ 26) := by
  rw [lsr_ofNat x r hx]
  apply BitVec.eq_of_toNat_eq
  have h2 : x / 2 ^ r < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, show 0x3ffffff % 2 ^ 64 = 2 ^ 26 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem s_addi (V : Vw) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    sem (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) V
      = setR V d (V.r n + imm.zeroExtend 64) := by
  refine sem_of (pc := 4#64) ?_
  simp only [execInstPure, execAddSubImm, r64_q809l _ _ _ n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 default V 0#64 4#64 d _ hd rfl

theorem s_subi (V : Vw) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    sem (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) V
      = setR V d (V.r n - imm.zeroExtend 64) :=
  sem_of (ex_subi64 default V 0#64 4#64 d n hd hn rfl imm)

theorem s_movz (V : Vw) (d : BitVec 5) (hd : (d == 31#5) = false) :
    sem (.moveWide .W32 .MOVZ (.gpr d) 0x0100#16 16) V = setR V d 0x1000000#64 := by
  refine sem_of (pc := 4#64) ?_
  simp only [execInstPure, execMoveWide]
  exact w32 default V 0#64 4#64 d _ hd rfl

theorem pack (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< 32 = BitVec.ofNat 64 (a + 2 ^ 32 * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show b * 2 ^ 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a + 2 ^ 32 * b < 2 ^ 64 by omega), Nat.or_comm, Nat.mul_comm b,
    ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

theorem add32_val (a b : Nat) (h : a + b < 2 ^ 32) :
    zx (lo32 (BitVec.ofNat 64 a) + lo32 (BitVec.ofNat 64 b) <<< (0 % 32))
      = BitVec.ofNat 64 (a + b) := by
  rw [zx_ofNat, Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.toNat_add, lo32_ofNat, lo32_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mod_eq_of_lt h]

theorem addlsr_val (a t : Nat) (ht : t < 2 ^ 32) (h : a + t / 2 ^ 8 < 2 ^ 32) :
    zx (lo32 (BitVec.ofNat 64 a) + lo32 (BitVec.ofNat 64 t) >>> 8)
      = BitVec.ofNat 64 (a + t / 2 ^ 8) := by
  rw [zx_ofNat, BitVec.toNat_add, BitVec.toNat_ushiftRight, lo32_ofNat, lo32_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt h]

/-! ## Memory -/

theorem wrote_read32 {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (a : BitVec 64)
    (h : ∀ i, i < 4 → ¬ A (a + BitVec.ofNat 64 i)) : m'.read32 a = m.read32 a := by
  refine read32_congr (P := fun x => ¬ A x) (fun x hx => w.rd x hx) _ ?_
  exact h

/-! ## The loop -/

theorem toNat_at (B : BitVec 64) (c : Nat) (h : B.toNat + c < 2 ^ 64) :
    (at_ B c).toNat = B.toNat + c := toNat_add_of_q809l B c h

theorem inHS {B : BitVec 64} (hb : B.toNat + 96 < 2 ^ 64) (c : Nat) (h1 : 36 ≤ c) (h2 : c + 4 ≤ 56) :
    InSet (HS B) (at_ B c) 4 := by
  intro i hi
  rw [at_add_q809l]
  unfold HS InRange
  rw [toNat_at B (c + i) (by omega), toNat_at B 36 (by omega)]
  omega

theorem notHS {B : BitVec 64} (hb : B.toNat + 96 < 2 ^ 64) (c : Nat) (h : c + 4 ≤ 36) :
    ∀ i, i < 4 → ¬ HS B (at_ B c + BitVec.ofNat 64 i) := by
  intro i hi
  rw [at_add_q809l]
  unfold HS InRange
  rw [toNat_at B (c + i) (by omega), toNat_at B 36 (by omega)]
  omega

theorem HS_rw {m : Memory} {B : BitVec 64} (hb : B.toNat + 96 < 2 ^ 64) (h : RwN m (at_ B 0) 56) :
    ∀ x, HS B x → IsRw m x := by
  intro x hx
  unfold HS InRange at hx
  rw [toNat_at B 36 (by omega)] at hx
  have e : x = at_ B 0 + BitVec.ofNat 64 (x.toNat - B.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [at_add_q809l, toNat_at B _ (by omega)]
    omega
  rw [e]
  exact h _ (by omega)

theorem Msg.next {m : Memory} {B p : BitVec 64} {len : Nat} (h : Msg m B p (len + 16)) :
    Msg m B (at_ p 16) len := by
  constructor
  · intro j hj
    rw [show at_ (at_ p 16) j = at_ p (16 + j) from at_add_q809l p 16 j]; exact h.rd _ (by omega)
  · intro j hj
    rw [show at_ (at_ p 16) j = at_ p (16 + j) from at_add_q809l p 16 j]; exact h.apart _ (by omega)

theorem hi_flag (n : Nat) (h : 16 * n < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 (16 * n)) (~~~(15#64)) true).2
      = decide (0 < n) := by
  rcases n with _ | n
  · decide
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(15#64)).zeroExtend 65 + (BitVec.ofNat 64 (16 * (n + 1))).zeroExtend 65)).toNat
      = 16 * (n + 1) + (2 ^ 64 - 15) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  have hc : (AddWithCarry64 (BitVec.ofNat 64 (16 * (n + 1))) (~~~(15#64)) true).2.c = true := by
    show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(15#64)).zeroExtend 65 + (BitVec.ofNat 64 (16 * (n + 1))).zeroExtend 65))).msb = true
    rw [BitVec.msb_eq_decide, e]
    simp only [decide_eq_true_eq]
    omega
  have hz : (AddWithCarry64 (BitVec.ofNat 64 (16 * (n + 1))) (~~~(15#64)) true).2.z = false := by
    have r : (AddWithCarry64 (BitVec.ofNat 64 (16 * (n + 1))) (~~~(15#64)) true).1
        = BitVec.ofNat 64 (16 * (n + 1) - 15) := by
      show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
        ((~~~(15#64)).zeroExtend 65 + (BitVec.ofNat 64 (16 * (n + 1))).zeroExtend 65))).truncate 64 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, e, BitVec.toNat_ofNat]
      omega
    show ((AddWithCarry64 (BitVec.ofNat 64 (16 * (n + 1))) (~~~(15#64)) true).1 == 0#64) = false
    rw [r, beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  show (_ && !_) = _
  rw [hc, hz]
  simp

set_option maxHeartbeats 4000000 in
theorem blkStep {E : Bool → State} (hR : Run E s₀) (B : BitVec 64) (r : Bool → L5)
    (m0 : Bool → Memory) (hm : ∀ b, BlkMem (m0 b) B (r b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (n : Nat) (p : BitVec 64) (h : Bool → L5) (V : Bool → Vw) (hlen : 16 * (n + 1) < 2 ^ 64)
    (hh : ∀ b, HB (h b)) (hmsg : ∀ b, Msg (m0 b) B p (16 * (n + 1)))
    (hV : ∀ b, LoopInv (V b) B p (16 * (n + 1)) (h b) (m0 b))
    (cont : ∀ W : Bool → Vw, (∀ b, StepOut (V b) (W b) B p (16 * n)
        (mulL (r b) (addT (h b) (word4 (m0 b) p 0 0) (word4 (m0 b) p 0 1) (word4 (m0 b) p 0 2)
          (word4 (m0 b) p 0 3))) (m0 b)) →
      Reach k s₀ (fun b => mk (E b) (W b) (if 0 < n then 0x10063bc#64 else 0x10064d8#64)) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x10063bc#64) Q := by
  have bnd : ∀ b, B.toNat + 96 < 2 ^ 64 := fun b => (hm b).bnd
  have cd : ∀ b (m : Memory), Wrote (HS B) (m0 b) m → Code m := fun b m w =>
    code_wrote_q809l (hm b).code w (HS_rw (bnd b) (hm b).rw)
  have rwm : ∀ b (m : Memory), Wrote (HS B) (m0 b) m → ∀ c n, c + n ≤ 56 → RwN m (at_ B c) n :=
    fun b m w c n hc i hi => by
      refine w.isRw ?_
      rw [at_add_q809l]
      have := (hm b).rw (c + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this
  have rdm : ∀ b (m : Memory), Wrote (HS B) (m0 b) m → ∀ c, c + 4 ≤ 16 → m.canRead (at_ p c) 4 = true :=
    fun b m w c hc => by
      refine canRead4 (fun i hi => ?_)
      rw [show at_ p c + BitVec.ofNat 64 i = at_ p (c + i) from at_add_q809l p c i]
      exact readable_congr (w.perm _) (w.vm _) ((hmsg b).rd _ (by omega))
  have msgv : ∀ b (m : Memory), Wrote (HS B) (m0 b) m → ∀ c, c + 4 ≤ 16 →
      m.read32 (at_ p c) = (m0 b).read32 (at_ p c) := fun b m w c hc => by
    refine wrote_read32 w _ (fun i hi => ?_)
    rw [show at_ p c + BitVec.ofNat 64 i = at_ p (c + i) from at_add_q809l p c i]
    exact (hmsg b).apart _ (by omega)
  have W32 : ∀ b (m : Memory) (c : Nat) (v : BitVec 32), Wrote (HS B) (m0 b) m → 36 ≤ c →
      c + 4 ≤ 56 → Wrote (HS B) (m0 b) (m.write32 (at_ B c) v) := fun b m c v w h1 h2 =>
    w.trans_q809l (Wrote.w32_q809l v (inHS (bnd b) c h1 h2) (rwm b m w c 4 h2))
  have e4 : ∀ c : Nat, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
  have p4 : ∀ c : Nat, at_ p c + 4#64 = at_ p (c + 4) := fun c => at_add_q809l p c 4
  obtain ⟨t, ht⟩ : ∃ t : Bool → Nat → Nat, t = fun b j => word4 (m0 b) p 0 j := ⟨_, rfl⟩
  have tl : ∀ b j, t b j < 2 ^ 32 := fun b j => by rw [ht]; exact BitVec.isLt _
  have tv : ∀ b (j c : Nat), c = 4 * j → (m0 b).read32 (at_ p c) = BitVec.ofNat 32 (t b j) :=
    fun b j c e => by
      rw [ht, e]
      show _ = BitVec.ofNat 32 ((m0 b).read32 (at_ p (16 * 0 + 4 * j))).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_zero, Nat.zero_add]
  have zr : ∀ n : Nat, n < 2 ^ 32 → zx (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := fun n hn => by
    rw [zx_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  -- ldp w13, w14, [x19] ; ldp w15, w16, [x19, #8]
  refine kldpW_q809l hR 0x10063bc#64 0x10063c0#64 0x53bc 13#5 14#5 19#5 0#64 (at_ p 0)
    (fun b => BitVec.ofNat 32 (t b 0)) (fun b => BitVec.ofNat 32 (t b 1)) (by decide +kernel)
    (fun b => cd b _ (hV b).wr) (hra _ (by decide)) rfl rfl rfl
    (fun b => by rw [(hV b).x19]; rfl)
    (fun b => rdm b _ (hV b).wr 0 (by omega))
    (fun b => by rw [p4]; exact rdm b _ (hV b).wr 4 (by omega))
    (fun b => (msgv b _ (hV b).wr 0 (by omega)).trans (tv b 0 0 rfl))
    (fun b => by rw [p4]; exact (msgv b _ (hV b).wr 4 (by omega)).trans (tv b 1 4 rfl)) ?_
  refine kldpW_q809l hR 0x10063c0#64 0x10063c4#64 0x53c0 15#5 16#5 19#5 8#64 (at_ p 8)
    (fun b => BitVec.ofNat 32 (t b 2)) (fun b => BitVec.ofNat 32 (t b 3)) (by decide +kernel)
    (fun b => cd b _ (hV b).wr) (hra _ (by decide)) rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).x19]
      rfl)
    (fun b => rdm b _ (hV b).wr 8 (by omega))
    (fun b => by rw [p4]; exact rdm b _ (hV b).wr 12 (by omega))
    (fun b => (msgv b _ (hV b).wr 8 (by omega)).trans (tv b 2 8 rfl))
    (fun b => by rw [p4]; exact (msgv b _ (hV b).wr 12 (by omega)).trans (tv b 3 12 rfl)) ?_
  have hraL : ∀ (o n len : Nat), 0x6000 ≤ o + 0x1000 → n < len → o + 4 * len ≤ 0x6000 → ∀ b,
      BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
    intro o n len h1 h2 h3 b
    refine hra _ ?_ b
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  refine kblk_q809l hR mE (by decide) 0x53c4 _ 0x10063c4#64 0x1006404#64 (by decide +kernel)
    (fun b => cd b _ (hV b).wr)
    (fun n hn b => hraL 0x53c4 n _ (by decide) hn (by decide) b) (by decide) (by decide) (by decide)
    (by decide) ?_
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => blk mE (setR (setR (setR (setR (V b)
      13#5 (zx (BitVec.ofNat 32 (t b 0)))) 14#5 (zx (BitVec.ofNat 32 (t b 1))))
      15#5 (zx (BitVec.ofNat 32 (t b 2)))) 16#5 (zx (BitVec.ofNat 32 (t b 3)))) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk mE (setR (setR (setR (setR (V b)
      13#5 (zx (BitVec.ofNat 32 (t b 0)))) 14#5 (zx (BitVec.ofNat 32 (t b 1))))
      15#5 (zx (BitVec.ofNat 32 (t b 2)))) 16#5 (zx (BitVec.ofNat 32 (t b 3))))) 0x1006404#64)
      = (fun b => mk (E b) (V1 b) 0x1006404#64) from by funext b; rw [hV1]]
  obtain ⟨a, ha⟩ : ∃ a : Bool → L5, a = fun b => addT (h b) (t b 0) (t b 1) (t b 2) (t b 3) :=
    ⟨_, rfl⟩
  have aab : ∀ b, AB (a b) := fun b => by rw [ha]; exact addT_AB (hh b) _ _ _ _ (tl b 3)
  have S1 : ∀ b, (V1 b).r 8#5 = BitVec.ofNat 64 (a b).l0 ∧
      (V1 b).r 9#5 = BitVec.ofNat 64 (a b).l1 ∧ (V1 b).r 10#5 = BitVec.ofNat 64 (a b).l2 ∧
      (V1 b).r 11#5 = BitVec.ofNat 64 (a b).l3 ∧ (V1 b).r 12#5 = BitVec.ofNat 64 (a b).l4 ∧
      (V1 b).r 19#5 = at_ p 16 ∧ (V1 b).r 2#5 = BitVec.ofNat 64 (16 * n) ∧
      (∀ j : BitVec 5, 20 ≤ j.toNat → (V1 b).r j = (V b).r j) ∧
      (V1 b).m = (V b).m ∧ (V1 b).sp = (V b).sp ∧ (V1 b).v = (V b).v := by
    intro b
    have t0 := tl b 0; have t1 := tl b 1; have t2 := tl b 2; have t3 := tl b 3
    obtain ⟨b0, b1, b2, b3, b4⟩ := hh b
    have x17 : (BitVec.ofNat 64 (t b 0 + 2 ^ 32 * t b 1) >>> 26) &&& 0x3ffffff#64
        = BitVec.ofNat 64 ((t b 0 / 2 ^ 26 + 2 ^ 6 * t b 1) % 2 ^ 26) := by
      rw [ubfx_val _ _ (by omega)]; congr 1; omega
    have x13 : (BitVec.ofNat 64 (t b 1 + 2 ^ 32 * t b 2) >>> 20) &&& 0x3ffffff#64
        = BitVec.ofNat 64 ((t b 1 / 2 ^ 20 + 2 ^ 12 * t b 2) % 2 ^ 26) := by
      rw [ubfx_val _ _ (by omega)]; congr 1; omega
    have x14 : (BitVec.ofNat 64 (t b 2 + 2 ^ 32 * t b 3) >>> 14) &&& 0x3ffffff#64
        = BitVec.ofNat 64 ((t b 2 / 2 ^ 14 + 2 ^ 18 * t b 3) % 2 ^ 26) := by
      rw [ubfx_val _ _ (by omega)]; congr 1; omega
    have w8 := add32_val (h b).l0 (t b 0 % 2 ^ 26) (by omega)
    have w12 := addlsr_val (h b).l4 (t b 3) t3 (by omega)
    have w9 := add32_val ((t b 0 / 2 ^ 26 + 2 ^ 6 * t b 1) % 2 ^ 26) (h b).l1 (by omega)
    have w10 := add32_val ((t b 1 / 2 ^ 20 + 2 ^ 12 * t b 2) % 2 ^ 26) (h b).l2 (by omega)
    have w11 := add32_val (h b).l3 ((t b 2 / 2 ^ 14 + 2 ^ 18 * t b 3) % 2 ^ 26) (by omega)
    have w12' := add32_val ((h b).l4 + t b 3 / 2 ^ 8) (2 ^ 24) (by omega)
    have p24 : (0x1000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 24) := by decide
    have sub16 : BitVec.ofNat 64 (16 * (n + 1)) - BitVec.zeroExtend 64 (16#12)
        = BitVec.ofNat 64 (16 * n) := by
      rw [show BitVec.zeroExtend 64 (16#12) = BitVec.ofNat 64 16 from by decide,
        show 16 * (n + 1) = 16 * n + 16 from by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    simp (config := { decide := true }) only [hV1, blk, mE, List.foldl_cons, List.foldl_nil,
      s_addi, s_subi, s_orr32, s_andi32_q809l, s_add32_q809l, s_addlsr32, s_ubfx64, s_movz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, rfl, rfl, rfl⟩
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).h8,
        zr, t0, ofNat_mask26, w8, ha, addT]
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).h9,
        zr, t0, t1, pack, x17]
      rw [w9, ha]; simp only [addT, Nat.add_comm]
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).h10,
        zr, t0, t1, t2, pack, x13]
      rw [w10, ha]; simp only [addT, Nat.add_comm]
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).h11,
        zr, t1, t2, t3, pack, x14]
      rw [w11, ha]; simp only [addT]
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).h12,
        zr, t3, w12, p24]
      rw [w12', ha]; simp only [addT]
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).x19]
      rfl
    case _ =>
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false, (hV b).x2, sub16]
    case _ =>
      have ne : ∀ c : BitVec 5, c.toNat < 20 → j ≠ c := fun c hc e => by rw [e] at hj; omega
      simp only [setR_r, set]
      simp only [if_neg (ne 2#5 (by decide)), if_neg (ne 8#5 (by decide)),
        if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)),
        if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)),
        if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)),
        if_neg (ne 19#5 (by decide))]
  -- store h + block
  have x20 : ∀ b, (V1 b).r 20#5 = B := fun b => by
    rw [(S1 b).2.2.2.2.2.2.2.1 20#5 (by decide), (hV b).x20]
  have w1 : ∀ b, Wrote (HS B) (m0 b) (V1 b).m := fun b => by
    rw [(S1 b).2.2.2.2.2.2.2.2.1]; exact (hV b).wr
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => ((V1 b).m.write32 (at_ B 36)
      (BitVec.ofNat 32 (a b).l0)).write32 (at_ B 36 + 4#64) (BitVec.ofNat 32 (a b).l1) := ⟨_, rfl⟩
  have w2 : ∀ b, Wrote (HS B) (m0 b) (M1 b) := fun b => by
    rw [hM1]; simp only [e4]
    exact W32 b _ _ _ (W32 b _ _ _ (w1 b) (by decide) (by decide)) (by decide) (by decide)
  refine kstpW_q809l hR 0x1006404#64 0x1006408#64 0x5404 8#5 9#5 20#5 36#64 (at_ B 36) _ _ M1
    (by decide +kernel) (fun b => cd b _ (w1 b)) (hra _ (by decide)) rfl rfl rfl
    (fun b => by rw [x20]; rfl)
    (fun b => by rw [(S1 b).1, lo32_ofNat]) (fun b => by rw [(S1 b).2.1, lo32_ofNat])
    (fun b => rwm b _ (w1 b) 36 4 (by omega))
    (fun b => by rw [e4]; exact rwm b _ (w1 b) 40 4 (by omega))
    (fun b => by rw [hM1]) ?_
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => ((M1 b).write32 (at_ B 44)
      (BitVec.ofNat 32 (a b).l2)).write32 (at_ B 44 + 4#64) (BitVec.ofNat 32 (a b).l3) := ⟨_, rfl⟩
  have w3 : ∀ b, Wrote (HS B) (m0 b) (M2 b) := fun b => by
    rw [hM2]; simp only [e4]
    exact W32 b _ _ _ (W32 b _ _ _ (w2 b) (by decide) (by decide)) (by decide) (by decide)
  refine kstpW_q809l hR 0x1006408#64 0x100640c#64 0x5408 10#5 11#5 20#5 44#64 (at_ B 44) _ _ M2
    (by decide +kernel) (fun b => cd b _ (w2 b)) (hra _ (by decide)) rfl rfl rfl
    (fun b => by rw [setM_r, x20]; rfl)
    (fun b => by rw [setM_r, (S1 b).2.2.1, lo32_ofNat])
    (fun b => by rw [setM_r, (S1 b).2.2.2.1, lo32_ofNat])
    (fun b => rwm b _ (w2 b) 44 4 (by omega))
    (fun b => by rw [e4]; exact rwm b _ (w2 b) 48 4 (by omega))
    (fun b => by rw [hM2]; rfl) ?_
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b => (M2 b).write32 (at_ B 52)
      (BitVec.ofNat 32 (a b).l4) := ⟨_, rfl⟩
  have w4 : ∀ b, Wrote (HS B) (m0 b) (M3 b) := fun b => by
    rw [hM3]; exact W32 b _ _ _ (w3 b) (by decide) (by decide)
  refine kstr_q809l hR 0x100640c#64 0x1006410#64 0x540c .W32 (.gpr 12#5) 20#5 52#64 (at_ B 52) _ (Or.inl rfl)
    (fun b => (V1 b).r 12#5) M3 (by decide +kernel) (fun b => cd b _ (w3 b)) (hra _ (by decide)) rfl
    (fun b => by rw [setM_r, setM_r, x20]; rfl)
    (fun b => rfl)
    (fun b => rwm b _ (w3 b) 52 4 (by omega))
    (fun b => by
      rw [hM3, (S1 b).2.2.2.2.1]
      show _ = Mem.write32 _ _ (lo32 (BitVec.ofNat 64 _))
      rw [lo32_ofNat]
      rfl) ?_
  -- multiply and reduce
  have keep3 : ∀ b (c : Nat), c + 4 ≤ 36 → (M3 b).read32 (at_ B c) = (m0 b).read32 (at_ B c) :=
    fun b c hc => wrote_read32 (w4 b) _ (notHS (bnd b) c hc)
  refine mulSeg_q809l hR (fun b => setM (setM (setM (V1 b) (M1 b)) (M2 b)) (M3 b)) B
    (fun b => (r b).l0) (fun b => (r b).l1) (fun b => (r b).l2) (fun b => (r b).l3)
    (fun b => (r b).l4) (fun b => (a b).l0) (fun b => (a b).l1) (fun b => (a b).l2)
    (fun b => (a b).l3) (fun b => (a b).l4) (fun b => ?_) hra (fun W hW => ?_)
  · have hb := hm b
    exact ⟨x20 b, (S1 b).1, (S1 b).2.1, (S1 b).2.2.1, (S1 b).2.2.2.1, (S1 b).2.2.2.2.1,
      (keep3 b 0 (by omega)).trans hb.m0, (keep3 b 4 (by omega)).trans hb.m4,
      (keep3 b 8 (by omega)).trans hb.m8, (keep3 b 12 (by omega)).trans hb.m12,
      (keep3 b 16 (by omega)).trans hb.m16, (keep3 b 20 (by omega)).trans hb.m20,
      (keep3 b 24 (by omega)).trans hb.m24, (keep3 b 28 (by omega)).trans hb.m28,
      (keep3 b 32 (by omega)).trans hb.m32, rwm b _ (w4 b) 0 56 (by omega), cd b _ (w4 b),
      hb.rb.b0, hb.rb.b1, hb.rb.b2, hb.rb.b3, hb.rb.b4, (aab b).b0, (aab b).b1, (aab b).b2,
      (aab b).b3, (aab b).b4⟩
  have w5 : ∀ b, Wrote (HS B) (m0 b) (W b).m := fun b => by
    rw [(hW b).m]; unfold putH
    exact W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (w4 b)
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)
  have x2W : ∀ b, (W b).r 2#5 = BitVec.ofNat 64 (16 * n) := fun b => by
    rw [(hW b).keep 2#5 (Or.inr rfl)]; exact (S1 b).2.2.2.2.2.2.1
  -- b.hi
  refine kpure_q809l hR W 0x10064d4#64 (if 0 < n then 0x10063bc#64 else 0x10064d8#64) 0x54d4
    (.bCond .HI 0xfffffffffffffee8#64) (by decide +kernel) (fun b => cd b _ (w5 b)) (hra _ (by decide))
    (fun b => ?_) (cont W (fun b => ?_))
  · have hc : ConditionHolds .HI (mk (E b) (W b) 0x10064d4#64).pstate = decide (0 < n) := by
      show ConditionHolds .HI (W b).ps = _
      rw [(hW b).ps]
      show ConditionHolds .HI (AddWithCarry64 ((V1 b).r 2#5) (~~~(15#64)) true).2 = _
      rw [(S1 b).2.2.2.2.2.2.1]
      exact hi_flag n (by omega)
    simp only [execInstPure, hc]
    by_cases hn : 0 < n
    · simp only [hn, decide_true, if_true]
      exact congrArg (mk (E b) (W b))
        (show (0x10064d4#64 + 0xfffffffffffffee8#64 : BitVec 64) = 0x10063bc#64 by decide)
    · simp only [hn, decide_false, Bool.false_eq_true, if_false]
      exact congrArg (mk (E b) (W b))
        (show (0x10064d4#64 + 4#64 : BitVec 64) = 0x10064d8#64 by decide)
  · have hw := hW b
    have g : mulL (r b) (a b) = mulL (r b) (addT (h b) (word4 (m0 b) p 0 0) (word4 (m0 b) p 0 1)
        (word4 (m0 b) p 0 2) (word4 (m0 b) p 0 3)) := by rw [ha, ht]
    rw [← g]
    have bb := bnd b
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat ∨ j = 2#5 → (W b).r j = (V1 b).r j := hw.keep
    refine ⟨⟨?_, x2W b, ?_, hw.h8, hw.h9, hw.h10, hw.h11, hw.h12, w5 b⟩, fun j hj => ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [kk _ (Or.inl (by decide))]; exact (S1 b).2.2.2.2.2.1
    · rw [kk _ (Or.inl (by decide))]; exact x20 b
    · rw [kk j (Or.inl (by omega))]; exact (S1 b).2.2.2.2.2.2.2.1 j hj
    · rw [hw.sp]; exact (S1 b).2.2.2.2.2.2.2.2.2.1
    · rw [hw.v]; exact (S1 b).2.2.2.2.2.2.2.2.2.2
    all_goals
      rw [hw.m]
      unfold putH
      simp (config := { decide := true }) (disch := omega) only [r32_w32, read32_write32_same_q809l]
      try rfl

theorem blkLoop {E : Bool → State} (hR : Run E s₀) (B : BitVec 64) (r : Bool → L5)
    (m0 : Bool → Memory) (hm : ∀ b, BlkMem (m0 b) B (r b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30) :
    ∀ (n : Nat) (p : BitVec 64) (h : Bool → L5) (V : Bool → Vw), 16 * (n + 1) < 2 ^ 64 →
      (∀ b, HB (h b)) → (∀ b, Msg (m0 b) B p (16 * (n + 1))) →
      (∀ b, LoopInv (V b) B p (16 * (n + 1)) (h b) (m0 b)) →
      (∀ W : Bool → Vw, (∀ b, LoopOut (V b) (W b) B (at_ p (16 * (n + 1)))
        (iter (r b) (m0 b) p (h b) (n + 1)) (m0 b)) →
        Reach k s₀ (fun b => mk (E b) (W b) 0x10064d8#64) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x10063bc#64) Q := by
  intro n
  induction n with
  | zero =>
    intro p h V hlen hh hmsg hV cont
    refine blkStep hR B r m0 hm hra 0 p h V hlen hh hmsg hV (fun W hW => ?_)
    refine cont W (fun b => ?_)
    have s := hW b
    exact ⟨s.inv.x19, s.inv.x2, s.keep, s.sp, s.v, s.inv.wr, s.m36, s.m40, s.m44, s.m48, s.m52⟩
  | succ n ih =>
    intro p h V hlen hh hmsg hV cont
    refine blkStep hR B r m0 hm hra (n + 1) p h V hlen hh hmsg hV (fun W hW => ?_)
    simp only [if_pos (Nat.succ_pos n)]
    refine ih (at_ p 16) (fun b => mulL (r b) (addT (h b) (word4 (m0 b) p 0 0) (word4 (m0 b) p 0 1)
        (word4 (m0 b) p 0 2) (word4 (m0 b) p 0 3))) W (by omega)
      (fun b => mulL_HB (hm b).rb (addT_AB (hh b) _ _ _ _ (BitVec.isLt _)))
      (fun b => (show Msg (m0 b) B p (16 * (n + 1) + 16) from hmsg b).next)
      (fun b => (hW b).inv) (fun X hX => ?_)
    refine cont X (fun b => ?_)
    have x := hX b
    have e1 : at_ (at_ p 16) (16 * (n + 1)) = at_ p (16 * (n + 1 + 1)) := by
      rw [show at_ (at_ p 16) (16 * (n + 1)) = at_ p (16 + 16 * (n + 1)) from at_add_q809l p 16 _,
        show 16 + 16 * (n + 1) = 16 * (n + 1 + 1) from by omega]
    have e2 := iter_shift (r b) (h b) (m0 b) p (n + 1)
    rw [← e1, e2]
    exact ⟨x.x19, x.x2, fun j hj => (x.keep j hj).trans ((hW b).keep j hj),
      x.sp.trans (hW b).sp, x.v.trans (hW b).v, x.wr, x.m36, x.m40, x.m44, x.m48, x.m52⟩

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyAcc
/-!
# q772 Poly1305: the block loop computes RFC 8439's `accumulate` (mod `2^130 - 5`)

Byte/word lemmas are copied from `Poly1305BoringsslV2.Bytes` (an older semantics).
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

theorem append_toNat' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem read32_toNat (m : Memory) (a : BitVec 64) :
    (m.read32 a).toNat = (m.read8 (a + BitVec.ofNat 64 0)).toNat +
      256 * (m.read8 (a + BitVec.ofNat 64 1)).toNat + 65536 * (m.read8 (a + BitVec.ofNat 64 2)).toNat +
      16777216 * (m.read8 (a + BitVec.ofNat 64 3)).toNat := by
  unfold Mem.read32
  simp only [append_toNat']
  omega

theorem bsum_succ (g : Nat → Nat) : ∀ n, bsum g (n + 1) = g 0 + 256 * bsum (fun j => g (j + 1)) n
  | 0 => by simp [bsum]
  | n + 1 => by
    rw [bsum, bsum_succ g n, bsum, Nat.pow_succ]
    ring

theorem bsum_zero : ∀ n, bsum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp [bsum, bsum_zero n]

theorem leBytesToNum_bsum : ∀ (bs : List (BitVec 8)) (n : Nat), bs.length ≤ n →
    leBytesToNum bs = bsum (fun j => (bs.getD j 0).toNat) n
  | [], n, _ => by
    have : (fun j => (([] : List (BitVec 8)).getD j 0).toNat) = fun _ => 0 := by funext j; simp
    rw [this, bsum_zero]; rfl
  | b :: bs, n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [bsum_succ]
    have := leBytesToNum_bsum bs n (by simp at h; omega)
    simp only [leBytesToNum, List.foldr_cons] at this ⊢
    rw [this]; simp

theorem leBytesToNum_append_one (bs : List (BitVec 8)) : leBytesToNum (bs ++ [1#8]) = leBytesToNum bs + 256 ^ bs.length := by
  induction bs with
  | nil => simp [leBytesToNum]
  | cons b bs ih =>
    simp only [leBytesToNum, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]; ring

/-! ## RFC 8439's loop -/

theorem accumulate_nil (R a : Nat) : accumulate R a [] = a := rfl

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

theorem accumulate_mod (R a a' : Nat) (L : List (BitVec 8)) (h : a % p1305 = a' % p1305) :
    accumulate R a L % p1305 = accumulate R a' L % p1305 := by
  by_cases h0 : L.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simpa [accumulate_nil] using h
  · have hpos : 0 < L.length := by omega
    have step : ∀ b, R * (a + b) % p1305 = R * (a' + b) % p1305 := by
      intro b; rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]
    by_cases hl : 16 ≤ L.length
    · rw [accumulate_long R a L hl, accumulate_long R a' L hl, step]
    · rw [accumulate_short R a L hpos (by omega), accumulate_short R a' L hpos (by omega), step]

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n → accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [accumulate_long R a (m1 ++ m2) (by simp; omega), accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ _ _ (by simp; omega)

theorem bytes_add (m : Memory) (a : BitVec 64) (n k : Nat) :
    ChachaPolyCt.readBytes m a (n + k)
      = ChachaPolyCt.readBytes m a n ++ ChachaPolyCt.readBytes m (at_ a n) k := by
  unfold ChachaPolyCt.readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left (fun j _ => ?_)
  show m.read8 (a + BitVec.ofNat 64 (n + j)) = m.read8 (at_ a n + BitVec.ofNat 64 j)
  rw [at_add_q809l]; rfl

theorem bytes_length (m : Memory) (a : BitVec 64) (n : Nat) :
    (ChachaPolyCt.readBytes m a n).length = n := by simp [ChachaPolyCt.readBytes]

/-- A block of the message as four words. -/
theorem block_val (m : Memory) (p : BitVec 64) :
    leBytesToNum (ChachaPolyCt.readBytes m p 16) = word4 m p 0 0 + 2 ^ 32 * word4 m p 0 1
      + 2 ^ 64 * word4 m p 0 2 + 2 ^ 96 * word4 m p 0 3 := by
  rw [leBytesToNum_bsum _ 16 (by rw [bytes_length])]
  have g : ∀ j < 16, ((ChachaPolyCt.readBytes m p 16).getD j 0).toNat
      = (m.read8 (at_ p j)).toNat := by
    intro j hj
    unfold ChachaPolyCt.readBytes
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  have w : ∀ j, word4 m p 0 j = (m.read8 (at_ p (4 * j))).toNat +
      256 * (m.read8 (at_ p (4 * j + 1))).toNat + 65536 * (m.read8 (at_ p (4 * j + 2))).toNat +
      16777216 * (m.read8 (at_ p (4 * j + 3))).toNat := fun j => by
    unfold word4
    rw [read32_toNat, at_add_q809l, at_add_q809l, at_add_q809l, at_add_q809l, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  simp only [bsum]
  rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega),
    g 5 (by omega), g 6 (by omega), g 7 (by omega), g 8 (by omega), g 9 (by omega),
    g 10 (by omega), g 11 (by omega), g 12 (by omega), g 13 (by omega), g 14 (by omega),
    g 15 (by omega), w 0, w 1, w 2, w 3]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  omega

theorem lv_addT (h : L5) (t0 t1 t2 t3 : Nat) (h0 : t0 < 2 ^ 32) (h1 : t1 < 2 ^ 32)
    (h2 : t2 < 2 ^ 32) (h3 : t3 < 2 ^ 32) :
    lv (addT h t0 t1 t2 t3)
      = lv h + (t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3 + 2 ^ 128) := by
  simp only [lv, addT]
  omega

theorem lv_mulL (r a : L5) : lv (mulL r a) % p1305 = lv r * lv a % p1305 := by
  have := mul_mod a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4
  exact this.trans (congrArg (· % p1305) (Nat.mul_comm _ _))

/-- One block: the new `h` is `r * (h + block)`. -/
theorem lv_step (r h : L5) (m : Memory) (p : BitVec 64) :
    lv (mulL r (addT h (word4 m p 0 0) (word4 m p 0 1) (word4 m p 0 2) (word4 m p 0 3))) % p1305
      = lv r * (lv h + leBytesToNum (ChachaPolyCt.readBytes m p 16 ++ [1#8])) % p1305 := by
  have w : ∀ j, word4 m p 0 j < 2 ^ 32 := fun j => BitVec.isLt _
  rw [lv_mulL, lv_addT _ _ _ _ _ (w 0) (w 1) (w 2) (w 3),
    leBytesToNum_append_one, bytes_length, block_val]
  rfl

theorem iter_acc (r : L5) (m : Memory) : ∀ (n : Nat) (p : BitVec 64) (h : L5),
    lv (iter r m p h n) % p1305
      = accumulate (lv r) (lv h) (ChachaPolyCt.readBytes m p (16 * n)) % p1305
  | 0, p, h => by simp [accumulate, ChachaPolyCt.readBytes, iter]
  | n + 1, p, h => by
    rw [iter_shift, iter_acc r m n, show 16 * (n + 1) = 16 + 16 * n from by omega, bytes_add,
      accumulate_append (lv r) 1 _ _ _ (bytes_length _ _ _),
      show p + 16#64 = at_ p 16 from rfl]
    refine accumulate_mod _ _ _ _ ?_
    rw [lv_step, accumulate_short _ _ _ (by rw [bytes_length]; omega) (Nat.le_of_eq (bytes_length _ _ _))]
    simp only [Nat.mul_one, Nat.mod_mod]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps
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

theorem kstpX_sp {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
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

theorem ex_subsp (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp 0x030#12 false) (mk E V pc)
      = mk E (setSp V (V.sp - 0x30#64)) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, if_true,
    subc64]
  rfl

theorem ex_addsp (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp 0x030#12 false) (mk E V pc)
      = mk E (setSp V (V.sp + 0x30#64)) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64]
  rfl

theorem ex_x29 (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false) (mk E V pc)
      = mk E (setR V 29#5 (V.sp + 0x10#64)) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc (pc + 4#64) 29#5 _ (by decide) rfl

theorem ex_mov (E : State) (V : Vw) (pc : BitVec 64) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r m)) (pc + 4#64) := by
  have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    exact BitVec.shiftLeft_zero _
  simp only [execInstPure, execLogicalShift, z, r64_q809l E V pc m hm, s, evalLogical, BitVec.zero_or]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

theorem align_iff (x : BitVec 64) : (x &&& 0b1111#64) = 0#64 ↔ x.toNat % 16 = 0 := by
  have e : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

theorem ex_cbz (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (z : V.r n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) (mk E V pc) = mk E V (pc + off) := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = 0#64 := (r64_q809l E V pc n h).trans z
  simp only [execInstPure, e, Bool.false_eq_true, if_false]
  rfl

theorem carry16 (x : BitVec 64) (h : 16 ≤ x.toNat) :
    ConditionHolds .CC (AddWithCarry64 x (~~~(16#64)) true).2 = false := by
  have e : ((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(16#64)).zeroExtend 65 + x.zeroExtend 65)).toNat = x.toNat + (2 ^ 64 - 16) := by
    simp only [if_true, BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  have hc : (AddWithCarry64 x (~~~(16#64)) true).2.c = true := by
    show (((if (true : Bool) then (1#65 : BitVec 65) else 0#65) +
      ((~~~(16#64)).zeroExtend 65 + x.zeroExtend 65))).msb = true
    rw [BitVec.msb_eq_decide, e]
    simp only [decide_eq_true_eq]
    omega
  show (!_) = false
  rw [hc]; rfl

theorem iter_congr (r : L5) (m m' : Memory) (p : BitVec 64) (h : L5) : ∀ (n : Nat),
    (∀ c, c + 4 ≤ 16 * n → m'.read32 (at_ p c) = m.read32 (at_ p c)) →
    iter r m' p h n = iter r m p h n
  | 0, _ => rfl
  | n + 1, hc => by
    have e : ∀ j, j < 4 → word4 m' p n j = word4 m p n j := fun j hj => by
      unfold word4
      rw [hc _ (by omega)]
    rw [iter, iter, iter_congr r m m' p h n (fun c h => hc c (by omega))]
    simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]

set_option maxHeartbeats 4000000 in
/-- `poly1305_update(B, p, 16 * (n + 1))` returns to `x30`, with `h` advanced over the blocks. -/
theorem blkCall {E : Bool → State} (hR : Run E s₀) (B p S ret : BitVec 64) (r h : Bool → L5)
    (n : Nat) (hlen : 16 * (n + 1) < 2 ^ 64) (V : Bool → Vw)
    (hV : ∀ b, CallIn (V b) B p n (h b) (r b)) (hS : ∀ b, (V b).sp = S)
    (h30 : ∀ b, (V b).r 30#5 = ret)
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw,
      (∀ b, CallOut (V b) (W b) B (iter (r b) (V b).m p (h b) (n + 1))) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006390#64) Q := by
  suffices key : (∀ b, S.toNat ≤ (s₀ b).sp.toNat) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x1006390#64) Q by
    intro h0
    exact key (fun b => by have := h0 b; rw [show (mk (E b) (V b) 0x1006390#64).sp = S from hS b] at this; exact this) h0
  intro hSS
  have bb : B.toNat + 96 < 2 ^ 64 := (hV false).bm.bnd
  have lo : 0x30 ≤ S.toNat := by rw [← hS false]; exact (hV false).lo
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = S - 0x30#64 := ⟨_, rfl⟩
  have Tn : T.toNat = S.toNat - 48 := by
    rw [hT, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using lo))]; rfl
  have al : (T &&& 0b1111#64) = 0#64 := by
    have h1 := (hV false).al
    rw [hS false, align_iff] at h1
    rw [align_iff, Tn]; omega
  have Sl := S.isLt
  have tb : T.toNat + 48 < 2 ^ 64 := by omega
  have TS : T + 0x30#64 = S := by rw [hT]; exact BitVec.sub_add_cancel _ _
  have stk : ∀ b, RwN (V b).m T 48 := fun b => by
    rw [hT, ← hS b]; exact (hV b).stk
  have inStk : ∀ c n, c + n ≤ 48 → InSet (Stk S) (at_ T c) n := by
    intro c n h i hi
    rw [at_add_q809l]
    show InRange (S - 0x30#64) 48 _
    rw [← hT]
    exact inRange_add T 48 (c + i) tb (by omega)
  have sub : ∀ b c n, c + n ≤ 48 → RwN (V b).m (at_ T c) n := fun b c n h i hi => by
    rw [at_add_q809l]; exact stk b (c + i) (by omega)
  have cd0 : ∀ b, Code (V b).m := fun b => (hV b).bm.code
  have e8 : ∀ c : Nat, at_ T c + 8#64 = at_ T (c + 8) := fun c => at_add_q809l T c 8
  have hraL : ∀ (o : Nat), 0x5000 ≤ o → o < 0x6000 → ∀ b,
      BitVec.ofNat 64 (0x1001000 + o) ≠ (s₀ b).regs.read 30 := by
    intro o h1 h2 b
    refine hra _ ?_ b
    rw [BitVec.toNat_ofNat]; omega
  -- sub sp, sp, #0x30
  refine kpure_q809l hR (fun b => setSp (V b) T) 0x1006390#64 0x1006394#64 0x5390
    (.addSubImm .W64 .SUB .sp .sp 0x030#12 false) (by decide +kernel) cd0 (hra _ (by decide))
    (fun b => by rw [ex_subsp, hS b, ← hT]; rfl) ?_
    (hspf := fun b _ => by show T.toNat ≤ _; rw [Tn]; have := hSS b; omega)
  -- stp x20, x19, [sp, #32]
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b => ((V b).m.write64 (at_ T 32) ((V b).r 20#5)).write64
      (at_ T 32 + 8#64) ((V b).r 19#5) := ⟨_, rfl⟩
  refine kstpX_sp hR 0x1006394#64 0x1006398#64 0x5394 20#5 19#5 32#64 (at_ T 32)
    (fun b => (V b).r 20#5) (fun b => (V b).r 19#5) M1 (by decide +kernel) cd0 (hra _ (by decide))
    rfl rfl (fun _ => al) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun b => sub b 32 8 (by omega)) (fun b => by rw [e8]; exact sub b 40 8 (by omega))
    (fun b => by rw [hM1]; rfl) ?_
  have w1 : ∀ b, Wrote (Stk S) (V b).m (M1 b) := fun b => by
    rw [hM1]; simp only [e8]
    refine (Wrote.w64_q809l _ (inStk 32 8 (by omega)) (sub b 32 8 (by omega))).trans_q809l
      (Wrote.w64_q809l _ (inStk 40 8 (by omega)) ?_)
    exact rwN_write64_q809l _ _ (sub b 40 8 (by omega))
  have stkrw : ∀ b x, Stk S x → IsRw (V b).m x := fun b x hx => by
    have hx' : InRange T 48 x := by rw [hT]; exact hx
    unfold InRange at hx'
    have e : x = at_ T (x.toNat - T.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have := x.isLt
      show _ = (T + BitVec.ofNat 64 _).toNat
      rw [toNat_add_of_q809l T _ (by omega)]
      omega
    have := stk b (x.toNat - T.toNat) (by omega)
    rwa [show T + BitVec.ofNat 64 (x.toNat - T.toNat) = at_ T (x.toNat - T.toNat) from rfl,
      ← e] at this
  have cdS : ∀ b (m : Memory), Wrote (Stk S) (V b).m m → Code m := fun b m w =>
    code_wrote_q809l (cd0 b) w (stkrw b)
  -- mov x19, x1 ; cmp x2, #16 ; mov x20, x0
  refine kpure_q809l hR (fun b => setR (setM (setSp (V b) T) (M1 b)) 19#5 p) 0x1006398#64 0x100639c#64 0x5398
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0) (by decide +kernel)
    (fun b => cdS b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide)]
      simp only [setM_r, setSp_r, (hV b).x1]; rfl) ?_
  obtain ⟨ps, hps⟩ : ∃ ps : Bool → PState,
      ps = fun b => (AddWithCarry64 ((V b).r 2#5) (~~~(16#64)) true).2 := ⟨_, rfl⟩
  refine kpure_q809l hR (fun b => { setR (setM (setSp (V b) T) (M1 b)) 19#5 p with ps := ps b })
    0x100639c#64 0x10063a0#64 0x539c
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false) (by decide +kernel)
    (fun b => cdS b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      have e : (mk (E b) (setR (setM (setSp (V b) T) (M1 b)) 19#5 p) 0x100639c#64).readReg .W64
          (.gpr 2#5) = (V b).r 2#5 := r64_q809l _ _ _ _ (by decide)
      simp only [execInstPure, execAddSubImm, e, evalAddSub, Bool.false_eq_true, if_false, if_true,
        hps]
      rfl) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b =>
      setR { setR (setM (setSp (V b) T) (M1 b)) 19#5 p with ps := ps b } 20#5 B := ⟨_, rfl⟩
  refine kpure_q809l hR V3 0x10063a0#64 0x10063a4#64 0x53a0
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) (by decide +kernel)
    (fun b => cdS b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV3]
      simp (config := { decide := true }) only [setR_r, set, if_false, setM_r, setSp_r, (hV b).x0]
      rfl) ?_
  have V3r : ∀ b (j : BitVec 5), j ≠ 19#5 → j ≠ 20#5 → (V3 b).r j = (V b).r j := fun b j h1 h2 => by
    rw [hV3]
    simp only [setR_r, set, if_neg h1, if_neg h2]
    rfl
  have V3m : ∀ b, (V3 b).m = M1 b := fun b => by rw [hV3]; rfl
  have V3sp : ∀ b, (V3 b).sp = T := fun b => by rw [hV3]; rfl
  have V3v : ∀ b, (V3 b).v = (V b).v := fun b => by rw [hV3]; rfl
  have V3x : ∀ b, (V3 b).r 19#5 = p ∧ (V3 b).r 20#5 = B := fun b => by
    rw [hV3]; exact ⟨rfl, rfl⟩
  -- stp x29, x30, [sp, #16]
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b => ((M1 b).write64 (at_ T 16) ((V b).r 29#5)).write64
      (at_ T 16 + 8#64) ret := ⟨_, rfl⟩
  have w2 : ∀ b, Wrote (Stk S) (V b).m (M2 b) := fun b => by
    rw [hM2]; simp only [e8]
    refine (w1 b).trans_q809l ((Wrote.w64_q809l _ (inStk 16 8 (by omega)) ((w1 b).rwN_q809l (sub b 16 8 (by omega)))).trans_q809l
      (Wrote.w64_q809l _ (inStk 24 8 (by omega)) ?_))
    exact rwN_write64_q809l _ _ ((w1 b).rwN_q809l (sub b 24 8 (by omega)))
  refine kstpX_sp hR 0x10063a4#64 0x10063a8#64 0x53a4 29#5 30#5 16#64 (at_ T 16)
    (fun b => (V b).r 29#5) (fun _ => ret) M2 (by decide +kernel)
    (fun b => by rw [V3m]; exact cdS b _ (w1 b)) (hra _ (by decide)) rfl rfl
    (fun b => by rw [V3sp]; exact al) (fun b => by rw [V3sp]; rfl)
    (fun b => V3r b _ (by decide) (by decide))
    (fun b => (V3r b _ (by decide) (by decide)).trans (h30 b))
    (fun b => by rw [V3m]; exact (w1 b).rwN_q809l (sub b 16 8 (by omega)))
    (fun b => by rw [V3m, e8]; exact (w1 b).rwN_q809l (sub b 24 8 (by omega)))
    (fun b => by rw [hM2, V3m]) ?_
  -- add x29, sp, #0x10
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b => setR (setM (V3 b) (M2 b)) 29#5 (T + 0x10#64) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V4 0x10063a8#64 0x10063ac#64 0x53a8
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false) (by decide +kernel)
    (fun b => cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => by rw [ex_x29, hV4]; simp only [setM_sp, V3sp]; rfl) ?_
  have V4m : ∀ b, (V4 b).m = M2 b := fun b => by rw [hV4]; rfl
  have V4sp : ∀ b, (V4 b).sp = T := fun b => by rw [hV4]; exact V3sp b
  have V4v : ∀ b, (V4 b).v = (V b).v := fun b => by rw [hV4]; exact V3v b
  have V4r : ∀ b (j : BitVec 5), j ≠ 29#5 → (V4 b).r j = (V3 b).r j := fun b j h => by
    rw [hV4]; simp only [setR_r, set, if_neg h]; rfl
  -- b.cc (not taken)
  refine kpure_q809l hR V4 0x10063ac#64 0x10063b0#64 0x53ac (.bCond .CC 0x12c#64) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      have c : ConditionHolds .CC (mk (E b) (V4 b) 0x10063ac#64).pstate = false := by
        show ConditionHolds .CC (V4 b).ps = false
        have : (V4 b).ps = (AddWithCarry64 ((V b).r 2#5) (~~~(16#64)) true).2 := by
          rw [hV4, hV3, hps]; rfl
        rw [this, (hV b).x2]
        exact carry16 _ (by rw [BitVec.toNat_ofNat]; omega)
      simp only [execInstPure, c, Bool.false_eq_true, if_false]
      exact congrArg (mk (E b) (V4 b))
        (show (0x10063ac#64 + 4#64 : BitVec 64) = 0x10063b0#64 by decide)) ?_
  -- the struct under the new memory
  have nstk : ∀ b i, i < 96 → ¬ Stk S (at_ B i) := fun b i hi => by
    rw [← hS b]; exact (hV b).sB i hi
  have kB : ∀ b c, c + 4 ≤ 96 → (M2 b).read32 (at_ B c) = (V b).m.read32 (at_ B c) := fun b c hc =>
    wrote_read32 (w2 b) _ (fun i hi => by
      rw [at_add_q809l]; exact nstk b _ (by omega))
  have bm2 : ∀ b, BlkMem (M2 b) B (r b) := fun b => by
    have x := (hV b).bm
    exact ⟨bb, (w2 b).rwN_q809l x.rw, cdS b _ (w2 b), x.rb, (kB b 0 (by omega)).trans x.m0,
      (kB b 4 (by omega)).trans x.m4, (kB b 8 (by omega)).trans x.m8,
      (kB b 12 (by omega)).trans x.m12, (kB b 16 (by omega)).trans x.m16,
      (kB b 20 (by omega)).trans x.m20, (kB b 24 (by omega)).trans x.m24,
      (kB b 28 (by omega)).trans x.m28, (kB b 32 (by omega)).trans x.m32⟩
  have rdB : ∀ b c n, c + n ≤ 56 → (M2 b).canRead (at_ B c) n = true := fun b c n hc => by
    refine canRead_rw_q809l (fun i hi => ?_)
    rw [at_add_q809l]
    have := (bm2 b).rw (c + i) (by omega)
    rwa [at_add_q809l, Nat.zero_add] at this
  have e4 : ∀ c : Nat, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
  have x20 : ∀ b, (V4 b).r 20#5 = B := fun b => by
    rw [V4r b _ (by decide)]; exact (V3x b).2
  -- load h
  refine kldpW_q809l hR 0x10063b0#64 0x10063b4#64 0x53b0 8#5 9#5 20#5 36#64 (at_ B 36)
    (fun b => BitVec.ofNat 32 (h b).l0) (fun b => BitVec.ofNat 32 (h b).l1) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide)) rfl rfl rfl
    (fun b => by rw [x20]; rfl)
    (fun b => by rw [V4m]; exact rdB b 36 4 (by omega))
    (fun b => by rw [V4m, e4]; exact rdB b 40 4 (by omega))
    (fun b => by rw [V4m]; exact (kB b 36 (by omega)).trans (hV b).m36)
    (fun b => by rw [V4m, e4]; exact (kB b 40 (by omega)).trans (hV b).m40) ?_
  refine kldpW_q809l hR 0x10063b4#64 0x10063b8#64 0x53b4 10#5 11#5 20#5 44#64 (at_ B 44)
    (fun b => BitVec.ofNat 32 (h b).l2) (fun b => BitVec.ofNat 32 (h b).l3) (by decide +kernel)
    (fun b => by rw [setR_m, setR_m, V4m]; exact cdS b _ (w2 b)) (hra _ (by decide)) rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, set, if_false, x20]; rfl)
    (fun b => by rw [setR_m, setR_m, V4m]; exact rdB b 44 4 (by omega))
    (fun b => by rw [setR_m, setR_m, V4m, e4]; exact rdB b 48 4 (by omega))
    (fun b => by rw [setR_m, setR_m, V4m]; exact (kB b 44 (by omega)).trans (hV b).m44)
    (fun b => by rw [setR_m, setR_m, V4m, e4]; exact (kB b 48 (by omega)).trans (hV b).m48) ?_
  refine kldrW_q809l hR 0x10063b8#64 0x10063bc#64 0x53b8 12#5 20#5 52#64 (at_ B 52)
    (fun b => BitVec.ofNat 32 (h b).l4) (by decide +kernel)
    (fun b => by rw [setR_m, setR_m, setR_m, setR_m, V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, set, if_false, x20]; rfl)
    (fun b => by rw [setR_m, setR_m, setR_m, setR_m, V4m]; exact rdB b 52 4 (by omega))
    (fun b => by
      rw [setR_m, setR_m, setR_m, setR_m, V4m]; exact (kB b 52 (by omega)).trans (hV b).m52) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => setR (setR (setR (setR (setR (V4 b)
      8#5 (zx (BitVec.ofNat 32 (h b).l0))) 9#5 (zx (BitVec.ofNat 32 (h b).l1)))
      10#5 (zx (BitVec.ofNat 32 (h b).l2))) 11#5 (zx (BitVec.ofNat 32 (h b).l3)))
      12#5 (zx (BitVec.ofNat 32 (h b).l4)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (setR (setR (setR (V4 b)
      8#5 (zx (BitVec.ofNat 32 (h b).l0))) 9#5 (zx (BitVec.ofNat 32 (h b).l1)))
      10#5 (zx (BitVec.ofNat 32 (h b).l2))) 11#5 (zx (BitVec.ofNat 32 (h b).l3)))
      12#5 (zx (BitVec.ofNat 32 (h b).l4))) 0x10063bc#64)
      = (fun b => mk (E b) (V5 b) 0x10063bc#64) from by funext b; rw [hV5]]
  have zr : ∀ n : Nat, n < 2 ^ 32 → zx (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := fun n hn => by
    rw [zx_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have V5m : ∀ b, (V5 b).m = M2 b := fun b => by rw [hV5]; exact V4m b
  have V5r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
      (V5 b).r j = (V4 b).r j := fun b j h1 h2 h3 h4 h5 => by
    rw [hV5]; simp only [setR_r, set, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have msg2 : ∀ b, Msg (M2 b) B p (16 * (n + 1)) := fun b =>
    ⟨fun j hj => readable_congr ((w2 b).perm _) ((w2 b).vm _) ((hV b).msg.rd j hj),
      (hV b).msg.apart⟩
  refine blkLoop hR B r M2 bm2 hra n p h V5 hlen (fun b => (hV b).hb) msg2 (fun b => ?_)
    (fun W hW => ?_)
  · obtain ⟨h0, h1, h2, h3, h4⟩ := (hV b).hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [V5m]; exact Wrote.refl_q809l _ _⟩
    · rw [V5r b _ (by decide) (by decide) (by decide) (by decide) (by decide), V4r b _ (by decide)]
      exact (V3x b).1
    · rw [V5r b _ (by decide) (by decide) (by decide) (by decide) (by decide), V4r b _ (by decide),
        V3r b _ (by decide) (by decide)]
      exact (hV b).x2
    · rw [V5r b _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x20 b
    all_goals
      rw [hV5]
      simp (config := { decide := true }) only [setR_r, set, if_true, if_false]
      exact zr _ (by omega)
  -- epilogue
  have x2W : ∀ b, (W b).r 2#5 = 0#64 := fun b => (hW b).x2
  have spW : ∀ b, (W b).sp = T := fun b => by
    rw [(hW b).sp, hV5]; exact V4sp b
  have wW : ∀ b, Wrote (fun x => HS B x ∨ Stk S x) (V b).m (W b).m := fun b =>
    ((w2 b).mono (fun _ h => Or.inr h)).trans_q809l ((hW b).wr.mono (fun _ h => Or.inl h))
  have cdW : ∀ b, Code (W b).m := fun b => by
    have x := (hW b).wr
    exact code_wrote_q809l (bm2 b).code x (HS_rw bb (bm2 b).rw)
  refine kpure_q809l hR W 0x10064d8#64 0x100657c#64 0x54d8 (.cbz .W64 false (.gpr 2#5) 0xa4#64)
    (by decide +kernel) cdW (hra _ (by decide))
    (fun b => by
      rw [ex_cbz _ _ _ _ _ (by decide) (x2W b)]
      exact congrArg (mk (E b) (W b))
        (show (0x10064d8#64 + 0xa4#64 : BitVec 64) = 0x100657c#64 by decide)) ?_
  have notHSstk : ∀ (b : Bool) c, c + 8 ≤ 48 → ∀ i, i < 8 → ¬ HS B (at_ T c + BitVec.ofNat 64 i) := by
    intro b c hc i hi hH
    unfold HS InRange at hH
    rw [toNat_at B 36 (by omega)] at hH
    have e : at_ T c + BitVec.ofNat 64 i = at_ B ((at_ T c + BitVec.ofNat 64 i).toNat - B.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have := (at_ T c + BitVec.ofNat 64 i).isLt
      rw [toNat_at B _ (by omega)]
      omega
    have s : Stk S (at_ T c + BitVec.ofNat 64 i) := inStk c 8 hc i hi
    rw [e] at s
    exact nstk b _ (by omega) s
  have rdW : ∀ b c, c + 8 ≤ 48 → (W b).m.read64 (at_ T c) = (M2 b).read64 (at_ T c) := fun b c hc =>
    read64_congr_q809l (P := fun x => ¬ HS B x) (fun x hx => (hW b).wr.rd x hx) _ (notHSstk b c hc)
  have crW : ∀ b c, c + 8 ≤ 48 → (W b).m.canRead (at_ T c) 8 = true := fun b c hc =>
    canRead_rw_q809l ((hW b).wr.rwN_q809l ((w2 b).rwN_q809l (sub b c 8 hc)))
  have apT : ∀ j o : Nat, j + 8 ≤ o ∨ o + 8 ≤ j → j < 48 → o < 48 → Apart (at_ T j) 8 (at_ T o) 8 :=
    fun j o h h1 h2 => ap_q809l T j 8 o 8 h (by omega) (by omega)
  have m32 : ∀ b, (M2 b).read64 (at_ T 32) = (V b).r 20#5 := fun b => by
    rw [hM2, hM1]; simp only [e8]
    rw [read64_write64_apart_q809l _ _ _ _ (apT 32 24 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (apT 32 16 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (apT 32 40 (by omega) (by omega) (by omega)),
      read64_write64_same_q809l]
  have m40 : ∀ b, (M2 b).read64 (at_ T 40) = (V b).r 19#5 := fun b => by
    rw [hM2, hM1]; simp only [e8]
    rw [read64_write64_apart_q809l _ _ _ _ (apT 40 24 (by omega) (by omega) (by omega)),
      read64_write64_apart_q809l _ _ _ _ (apT 40 16 (by omega) (by omega) (by omega)),
      read64_write64_same_q809l]
  have m16 : ∀ b, (M2 b).read64 (at_ T 16) = (V b).r 29#5 := fun b => by
    rw [hM2]; simp only [e8]
    rw [read64_write64_apart_q809l _ _ _ _ (apT 16 24 (by omega) (by omega) (by omega)),
      read64_write64_same_q809l]
  have m24 : ∀ b, (M2 b).read64 (at_ T 24) = ret := fun b => by
    rw [hM2]; simp only [e8]
    rw [read64_write64_same_q809l]
  refine kldpX_sp_q809l hR 0x100657c#64 0x1006580#64 0x557c 20#5 19#5 32#64 (at_ T 32)
    (fun b => (V b).r 20#5) (fun b => (V b).r 19#5) (by decide +kernel) cdW (hra _ (by decide))
    rfl rfl (fun b => by rw [spW]; exact al) (fun b => by rw [spW]; rfl)
    (fun b => crW b 32 (by omega)) (fun b => by rw [e8]; exact crW b 40 (by omega))
    (fun b => (rdW b 32 (by omega)).trans (m32 b))
    (fun b => by rw [e8]; exact (rdW b 40 (by omega)).trans (m40 b)) ?_
  refine kldpX_sp_q809l hR 0x1006580#64 0x1006584#64 0x5580 29#5 30#5 16#64 (at_ T 16)
    (fun b => (V b).r 29#5) (fun _ => ret) (by decide +kernel) cdW (hra _ (by decide))
    rfl rfl (fun b => by rw [setR_sp, setR_sp, spW]; exact al)
    (fun b => by rw [setR_sp, setR_sp, spW]; rfl)
    (fun b => crW b 16 (by omega)) (fun b => by rw [e8]; exact crW b 24 (by omega))
    (fun b => (rdW b 16 (by omega)).trans (m16 b))
    (fun b => by rw [e8]; exact (rdW b 24 (by omega)).trans (m24 b)) ?_
  obtain ⟨W1, hW1⟩ : ∃ W1 : Bool → Vw, W1 = fun b => setR (setR (setR (setR (W b)
      20#5 ((V b).r 20#5)) 19#5 ((V b).r 19#5)) 29#5 ((V b).r 29#5)) 30#5 ret := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (setR (setR (W b)
      20#5 ((V b).r 20#5)) 19#5 ((V b).r 19#5)) 29#5 ((V b).r 29#5)) 30#5 ret) 0x1006584#64)
      = (fun b => mk (E b) (W1 b) 0x1006584#64) from by funext b; rw [hW1]]
  have W1m : ∀ b, (W1 b).m = (W b).m := fun b => by rw [hW1]; rfl
  have W1sp : ∀ b, (W1 b).sp = T := fun b => by rw [hW1]; exact spW b
  have W130 : ∀ b, (W1 b).r 30#5 = ret := fun b => by rw [hW1]; rfl
  refine kpure_q809l hR (fun b => setSp (W1 b) S) 0x1006584#64 0x1006588#64 0x5584
    (.addSubImm .W64 .ADD .sp .sp 0x030#12 false) (by decide +kernel)
    (fun b => by rw [W1m]; exact cdW b) (hra _ (by decide))
    (fun b => by rw [ex_addsp, W1sp, TS]; rfl) ?_ (hspf := fun b _ => hSS b)
  refine kpure_q809l hR (fun b => setSp (W1 b) S) 0x1006588#64 ret 0x5588 (.ret (.gpr 30#5))
    (by decide +kernel) (fun b => by rw [setSp_m, W1m]; exact cdW b) (hra _ (by decide))
    (fun b => by rw [ex_ret_q809l _ _ _ _ (by decide), setSp_r, W130]) ?_
  refine cont _ (fun b => ?_)
  have lw := hW b
  have it : iter (r b) (M2 b) p (h b) (n + 1) = iter (r b) (V b).m p (h b) (n + 1) :=
    iter_congr _ _ _ _ _ _ (fun c hc => wrote_read32 (w2 b) _ (fun i hi hs => by
      rw [show at_ p c + BitVec.ofNat 64 i = at_ p (c + i) from at_add_q809l p c i, ← hS b] at hs
      exact (hV b).sp_msg _ (by omega) hs))
  refine ⟨fun j hj => ?_, (hS b).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setSp_r, hW1]
    simp only [setR_r, set]
    by_cases e30 : j = 30#5
    · rw [if_pos e30, e30, h30]
    by_cases e29 : j = 29#5
    · rw [if_neg e30, if_pos e29, e29]
    by_cases e19 : j = 19#5
    · rw [if_neg e30, if_neg e29, if_pos e19, e19]
    by_cases e20 : j = 20#5
    · rw [if_neg e30, if_neg e29, if_neg e19, if_pos e20, e20]
    rw [if_neg e30, if_neg e29, if_neg e19, if_neg e20]
    have ge : 20 ≤ j.toNat := by
      refine Nat.lt_of_le_of_ne hj (fun e => e19 ?_) |> fun h => h
      exact BitVec.eq_of_toNat_eq (by rw [← e]; rfl)
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [lw.keep j ge, V5r b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)) (ne _ (by decide)), V4r b j e29, V3r b j e19 e20]
  · rw [setSp_v, hW1]; show (W b).v = _; rw [lw.v, hV5]; exact V4v b
  · rw [setSp_m, W1m, hS b]; exact wW b
  all_goals
    rw [setSp_m, W1m, ← it]
  exacts [lw.m36, lw.m40, lw.m44, lw.m48, lw.m52]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpdSteps
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: more step lemmas (byte loads and stores, `ldr x`, pre/post-indexed pairs, `bl`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kldrX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n : BitVec 5) (off ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hr : ∀ b, (V b).m.canRead ea 8 = true) (hv : ∀ b, (V b).m.read64 ea = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d (v b)) pc') Q)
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
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr
  have rs : ∀ b, (mk (E b) (V b) pcv).mem.readSized .X64 false ea = v b := fun b => hv b
  refine kstep hR _ pcv pc' o _ [.memRead ea 8] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rs b, hpc]
    exact w64 (E b) (V b) pcv (pcv + 4#64) d (v b) hd rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

/-- The common part of the three byte loads. -/
theorem kldrbG {E : Bool → State} (hR : Run E s₀) {V W : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (addr : AddrMode) (d : BitVec 5) (ea : BitVec 64)
    (v : Bool → BitVec 8) (wb : Option (Reg × BitVec 64))
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) addr))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true)
    (hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, wb))
    (hr : ∀ b, IsReadable (V b).m ea) (hv : ∀ b, (V b).m.read8 ea = v b)
    (hx : ∀ b, ((match wb with
        | some (base, nb) => (mk (E b) (V b) pcv).writeReg64 base nb
        | none => mk (E b) (V b) pcv).writeReg .W32 (.gpr d) ((v b).zeroExtend 64)).advancePC
      = mk (E b) (W b) pc')
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 1 = true := fun b => canRead1 (hr b)
  have rs : ∀ b, (mk (E b) (V b) pcv).mem.readSized .B8 false ea = (v b).zeroExtend 64 :=
    fun b => congrArg (BitVec.zeroExtend 64) (hv b)
  refine kstep hR W pcv pc' o _ [.memRead ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp) hspf
  · simp only [execInstPure, execLdr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rs b]
    exact hx b
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

theorem zx8 (x : BitVec 8) : zx (lo32 (x.zeroExtend 64)) = x.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_zx, toNat_lo32]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem ev_reg (E : State) (V : Vw) (pc : BitVec 64) (n m : BitVec 5) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    evalAddrMode (mk E V pc) (.RegOffset (.gpr n) (.gpr m) .UXTX 0) = (V.r n + V.r m, none) := by
  have a : (mk E V pc).readReg64 (.gpr n) = V.r n := r64_q809l _ _ _ n hn
  have b : (mk E V pc).readReg64 (.gpr m) = V.r m := r64_q809l _ _ _ m hm
  have e : extendVal .W64 (V.r m) .UXTX 0 = V.r m := by
    show V.r m <<< 0 = V.r m
    exact BitVec.shiftLeft_zero _
  simp only [evalAddrMode, a, b, e]

theorem kldrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n m : BitVec 5) (ea : BitVec 64) (v : Bool → BitVec 8)
    (hdec : decode (word o)
      = some (.ldr .W32 .B8 false (.gpr d) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hr : ∀ b, IsReadable (V b).m ea) (hv : ∀ b, (V b).m.read8 ea = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) d ((v b).zeroExtend 64)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kldrbG hR pcv pc' o _ d ea v none hdec hc hra (fun _ => rfl)
    (fun b => by rw [ev_reg _ _ _ _ _ hn hm, hea b]) hr hv (fun b => ?_) h ha ho h4
  have := w32 (E b) (V b) pcv pc' d ((v b).zeroExtend 64) hd hpc
  rwa [zx8] at this

theorem kldrbP {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d n : BitVec 5) (off ea : BitVec 64) (v : Bool → BitVec 8)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, IsReadable (V b).m ea) (hv : ∀ b, (V b).m.read8 ea = v b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) n (ea + off)) d ((v b).zeroExtend 64)) pc')
      Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kldrbG hR pcv pc' o _ d ea v (some (.gpr n, ea + off)) hdec hc hra (fun _ => rfl)
    (fun b => by
      have a : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
      simp only [evalAddrMode, a, hea b]) hr hv (fun b => ?_) h ha ho h4
  have e : (mk (E b) (V b) pcv).writeReg64 (.gpr n) (ea + off)
      = mk (E b) (setR (V b) n (ea + off)) pcv := by
    simp only [CpuState.writeReg64, hn, Bool.false_eq_true, if_false]; rfl
  show ((((mk (E b) (V b) pcv).writeReg64 (.gpr n) (ea + off)).writeReg .W32 (.gpr d)
    ((v b).zeroExtend 64))).advancePC = _
  rw [e]
  have := w32 (E b) (setR (V b) n (ea + off)) pcv pc' d ((v b).zeroExtend 64) hd hpc
  rwa [zx8] at this

theorem kstrbR {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t n m : BitVec 5) (ea : BitVec 64) (v : Bool → BitVec 8)
    (m' : Bool → Memory)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (ht : (t == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hea : ∀ b, (V b).r n + (V b).r m = ea)
    (hv : ∀ b, ((V b).r t).truncate 8 = v b) (hw : ∀ b, RwN (V b).m ea 1)
    (hm' : ∀ b, m' b = (V b).m.write8 ea (v b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)
      = (ea, none) := fun b => by rw [ev_reg _ _ _ _ _ hn hm, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)
      = true := fun _ => rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 1 = true := fun b => canWrite_rw_q809l (hw b)
  have rt : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr t) = (V b).r t := fun b => r64_q809l _ _ _ t ht
  have wz : ∀ b, (mk (E b) (V b) pcv).mem.writeSized .B8 ea ((V b).r t) = (V b).m.write8 ea (v b) :=
    fun b => congrArg ((V b).m.write8 ea) (hv b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 1] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStr, hal b, hev b, MemWidth.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, rt b, wz b, hm' b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, c b, MemWidth.bytes, Bool.not_true,
      Bool.false_eq_true, if_false]

/-- `stp x, x, [sp, #off]!`. -/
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
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → ea.toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PreIndex .sp off) = (ea, some (.sp, ea)) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 .sp = (V b).sp := rfl
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PreIndex .sp off) = true := fun b => by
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

theorem ex_bl (E : State) (V : Vw) (pc off : BitVec 64) :
    execInstPure (.bl off) (mk E V pc) = mk E (setR V 30#5 (pc + 4#64)) (pc + off) := by
  rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem cmpf_z (a b : BitVec 64) : (cmpf a b).z = decide (a = b) := by
  show ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [sub_res, beq_eq_decide, decide_eq_decide]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

theorem ex_subsi (E : State) (V : Vw) (pc : BitVec 64) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setPs (setR V d (V.r n - imm.zeroExtend 64)) (cmpf (V.r n) (imm.zeroExtend 64)))
        (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, CpuState.writeReg, CpuState.writeReg64, hd, sub_res]
  rfl

theorem ex_cmpr (E : State) (V : Vw) (pc : BitVec 64) (n m : BitVec 5)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setPs V (cmpf (V.r n) (V.r m))) (pc + 4#64) := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    exact BitVec.shiftLeft_zero _
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, if_true]
  rfl

/-! ## Copies into the buffer -/

theorem at_inj (B : BitVec 64) (hb : B.toNat + 96 < 2 ^ 64) (i j : Nat) (hi : i < 96) (hj : j < 96)
    (h : at_ B i = at_ B j) : i = j := by
  have := congrArg BitVec.toNat h
  rw [toNat_at B i (by omega), toNat_at B j (by omega)] at this
  omega

theorem Copied.zero (m0 : Memory) (B src : BitVec 64) (u : Nat) : Copied m0 m0 B src u 0 :=
  ⟨Wrote.refl_q809l _ _, fun _ h => by omega⟩

section
variable {m0 m : Memory} {B src : BitVec 64} {u c i : Nat}

theorem Copied.readSrc (hp : CopyPre m0 B src u c) (h : Copied m0 m B src u i) (hi : i ≤ c) (j : Nat)
    (hj : j < c) : m.read8 (at_ src j) = m0.read8 (at_ src j) ∧ IsReadable m (at_ src j) := by
  refine ⟨h.wr.rd _ (fun hx => hp.dis j hj ?_), readable_congr (h.wr.perm _) (h.wr.vm _) (hp.rd j hj)⟩
  have := hp.fit
  have := hp.bnd
  obtain ⟨t, ht, e⟩ := inR_inv_q809l B _ hp.bnd (56 + u) i (by omega) hx
  rw [e, show 56 + u + t = 0 + (56 + u + t) from by omega]
  exact inR_q809l B hp.bnd 0 96 _ (by omega) (by omega)

theorem Copied.rwAt (hp : CopyPre m0 B src u c) (h : Copied m0 m B src u i) (o n : Nat)
    (hn : o + n ≤ 96) : RwN m (at_ B o) n := by
  intro j hj
  refine h.wr.isRw ?_
  rw [at_add_q809l]
  have := hp.rw (o + j) (by omega)
  rwa [at_add_q809l, Nat.zero_add] at this

theorem Copied.succ (hp : CopyPre m0 B src u c) (h : Copied m0 m B src u i) (hi : i < c) :
    Copied m0 (m.write8 (at_ B (56 + u + i)) (m0.read8 (at_ src i))) B src u (i + 1) := by
  have := hp.fit
  have hb := hp.bnd
  have rwi : IsRw m (at_ B (56 + u + i)) := by
    have := h.rwAt hp (56 + u + i) 1 (by omega) 0 (by omega)
    rwa [BitVec.add_zero] at this
  refine ⟨?_, fun j hj => ?_⟩
  · refine (h.wr.mono (B := InRange (at_ B (56 + u)) (i + 1)) (fun x hx => ?_)).trans_q809l
      (Wrote.w8 _ (inR_q809l B hb (56 + u) (i + 1) i (by omega) (by omega)) rwi)
    unfold InRange at hx ⊢
    omega
  · rw [read8_write8]
    by_cases e : j = i
    · subst e; rw [if_pos rfl]
    · rw [if_neg (fun he => e (by
        have := at_inj B hb _ _ (by omega) (by omega) he
        omega))]
      exact h.rd j (by omega)

end

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

theorem copy2 {E : Bool → State} (hR : Run E s₀) (B src : BitVec 64) (c : Nat) (hc : 1 ≤ c)
    (m0 : Bool → Memory) (hp : ∀ b, CopyPre (m0 b) B src 0 c) (hcode : ∀ b, Code (m0 b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (V0 : Bool → Vw)
    (cont : ∀ W : Bool → Vw, (∀ b, ∃ m, Copied (m0 b) m B src 0 c ∧ Tail (V0 b) (W b) m) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x100637c#64) Q) :
    ∀ (d i : Nat) (V : Bool → Vw), i + d + 1 = c →
      (∀ b, (V b).r 8#5 = BitVec.ofNat 64 i ∧ (V b).r 20#5 = src ∧ (V b).r 9#5 = at_ B 56 ∧
        (V b).r 19#5 = BitVec.ofNat 64 c) →
      (∀ b, Copied (m0 b) (V b).m B src 0 i ∧ Tail (V0 b) (V b) (V b).m) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x1006368#64) Q := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro i V hd hr hI
    have fit := (hp false).fit
    have bnd := (hp false).bnd
    have cd : ∀ b (m : Memory), Copied (m0 b) m B src 0 i → Code m := fun b m h =>
      code_wrote_q809l (hcode b) h.wr (fun x hx => by
        obtain ⟨t, ht, e⟩ := inR_inv_q809l B x bnd (56 + 0) i (by omega) hx
        rw [e]
        have := (hp b).rw (56 + 0 + t) (by omega)
        rwa [at_add_q809l, Nat.zero_add] at this)
    refine kldrbR hR 0x1006368#64 0x100636c#64 0x5368 10#5 20#5 8#5 (at_ src i)
      (fun b => (m0 b).read8 (at_ src i)) (by decide +kernel) (fun b => cd b _ (hI b).1)
      (hra _ (by decide)) rfl rfl rfl
      (fun b => by rw [(hr b).2.1, (hr b).1]; rfl)
      (fun b => ((hI b).1.readSrc (hp b) (by omega) i (by omega)).2)
      (fun b => ((hI b).1.readSrc (hp b) (by omega) i (by omega)).1) ?_
    obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => (V b).m.write8 (at_ B (56 + 0 + i))
        ((m0 b).read8 (at_ src i)) := ⟨_, rfl⟩
    have CM : ∀ b, Copied (m0 b) (M b) B src 0 (i + 1) := fun b => by
      rw [hM]; exact (hI b).1.succ (hp b) (by omega)
    refine kstrbR hR 0x100636c#64 0x1006370#64 0x536c 10#5 9#5 8#5 (at_ B (56 + 0 + i))
      (fun b => (m0 b).read8 (at_ src i)) M (by decide +kernel) (fun b => cd b _ (hI b).1)
      (hra _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, set, if_false, (hr b).2.2.1, (hr b).1]
        rw [at_add_q809l])
      (fun b => by
        simp (config := { decide := true }) only [setR_r, set, if_true]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        have := ((m0 b).read8 (at_ src i)).isLt
        omega)
      (fun b => (hI b).1.rwAt (hp b) _ 1 (by omega))
      (fun b => by rw [hM]; rfl) ?_
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b =>
        setM (setR (V b) 10#5 (((m0 b).read8 (at_ src i)).zeroExtend 64)) (M b) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b)
        (setM (setR (V b) 10#5 (((m0 b).read8 (at_ src i)).zeroExtend 64)) (M b)) 0x1006370#64)
        = (fun b => mk (E b) (V1 b) 0x1006370#64) from by funext b; rw [hV1]]
    have cd1 : ∀ b, Code (M b) := fun b =>
      code_wrote_q809l (hcode b) (CM b).wr (fun x hx => by
        obtain ⟨t, ht, e⟩ := inR_inv_q809l B x bnd (56 + 0) (i + 1) (by omega) hx
        rw [e]
        have := (hp b).rw (56 + 0 + t) (by omega)
        rwa [at_add_q809l, Nat.zero_add] at this)
    -- add x8, x8, #1
    obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b =>
        setR (V1 b) 8#5 (BitVec.ofNat 64 (i + 1)) := ⟨_, rfl⟩
    have V1m : ∀ b, (V1 b).m = M b := fun b => by rw [hV1]; rfl
    refine kpure_q809l hR V2 0x1006370#64 0x1006374#64 0x5370
      (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false) (by decide +kernel)
      (fun b => by rw [V1m]; exact cd1 b) (hra _ (by decide))
      (fun b => by
        have x := ex_addi64 (E b) (V1 b) 0x1006370#64 0x1006374#64 8#5 8#5 rfl rfl (by decide)
          0x001#12
        rw [x, hV2]
        have e : (V1 b).r 8#5 = BitVec.ofNat 64 i := by
          rw [hV1]
          simp (config := { decide := true }) only [setM_r, setR_r, set, if_false]
          exact (hr b).1
        simp only [e]
        rw [BitVec.ofNat_add]; rfl) ?_
    obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b =>
        setPs (V2 b) (cmpf (BitVec.ofNat 64 c) (BitVec.ofNat 64 (i + 1))) := ⟨_, rfl⟩
    have V2m : ∀ b, (V2 b).m = M b := fun b => by rw [hV2]; exact V1m b
    have V2r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 10#5 → (V2 b).r j = (V b).r j :=
      fun b j h8 h10 => by
        rw [hV2, hV1]; simp only [setR_r, setM_r, set, if_neg h8, if_neg h10]
    refine kpure_q809l hR V3 0x1006374#64 0x1006378#64 0x5374
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
      (fun b => by rw [V2m]; exact cd1 b) (hra _ (by decide))
      (fun b => by
        rw [ex_cmpr _ _ _ _ _ (by decide) (by decide), hV3,
          V2r b 19#5 (by decide) (by decide), (hr b).2.2.2,
          show (V2 b).r 8#5 = BitVec.ofNat 64 (i + 1) from by rw [hV2]; rfl]
        rfl) ?_
    have V3m : ∀ b, (V3 b).m = M b := fun b => by rw [hV3]; exact V2m b
    have z : ∀ b, ConditionHolds .NE (V3 b).ps = decide (i + 1 ≠ c) := fun b => by
      rw [hV3]
      show (!(cmpf _ _).z) = _
      rw [cmpf_z, ← decide_not, decide_eq_decide]
      refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    have T3 : ∀ b, Tail (V0 b) (V3 b) (V3 b).m := fun b => by
      have t := (hI b).2
      refine ⟨fun j h8 h10 => ?_, ?_, ?_, rfl⟩
      · rw [hV3, setPs_r, V2r b j h8 h10]; exact t.keep j h8 h10
      · rw [hV3, hV2, hV1]; exact t.sp
      · rw [hV3, hV2, hV1]; exact t.v
    refine kpure_q809l hR V3 0x1006378#64 (if decide (i + 1 ≠ c) then 0x1006368#64 else 0x100637c#64) 0x5378
      (.bCond .NE 0xfffffffffffffff0#64) (by decide +kernel)
      (fun b => by rw [V3m]; exact cd1 b) (hra _ (by decide))
      (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (z b) (by
        by_cases h : i + 1 = c <;> simp [h])) ?_
    by_cases h : i + 1 = c
    · simp only [h, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      refine cont V3 (fun b => ⟨M b, h ▸ CM b, ?_⟩)
      rw [← V3m]; exact T3 b
    · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true]
      refine ih (d - 1) (by omega) (i + 1) V3 (by omega) (fun b => ?_)
        (fun b => ⟨by rw [V3m]; exact CM b, T3 b⟩)
      refine ⟨by rw [hV3, hV2]; rfl, ?_, ?_, ?_⟩
      · rw [hV3, setPs_r, V2r b _ (by decide) (by decide)]; exact (hr b).2.1
      · rw [hV3, setPs_r, V2r b _ (by decide) (by decide)]; exact (hr b).2.2.1
      · rw [hV3, setPs_r, V2r b _ (by decide) (by decide)]; exact (hr b).2.2.2

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

theorem copy1 {E : Bool → State} (hR : Run E s₀) (B src : BitVec 64) (u c : Nat) (hc : 1 ≤ c)
    (m0 : Bool → Memory) (hp : ∀ b, CopyPre (m0 b) B src u c) (hcode : ∀ b, Code (m0 b))
    (hu : ∀ b, (m0 b).read64 (at_ B 72) = BitVec.ofNat 64 u)
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (V0 : Bool → Vw)
    (cont : ∀ W : Bool → Vw, (∀ b, ∃ m, Copied (m0 b) m B src u c ∧ Head (V0 b) (W b) m) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x1006308#64) Q) :
    ∀ (d i : Nat) (V : Bool → Vw), i + d + 1 = c →
      (∀ b, (V b).r 21#5 = B ∧ (V b).r 10#5 = at_ src i ∧ (V b).r 9#5 = at_ B (56 + i) ∧
        (V b).r 11#5 = BitVec.ofNat 64 (c - i)) →
      (∀ b, Copied (m0 b) (V b).m B src u i ∧ Head (V0 b) (V b) (V b).m) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x10062f0#64) Q := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro i V hd hr hI
    have fit := (hp false).fit
    have bnd := (hp false).bnd
    have cd : ∀ b (n : Nat), n ≤ c → ∀ (m : Memory), Copied (m0 b) m B src u n → Code m :=
      fun b n hn m h => code_wrote_q809l (hcode b) h.wr (fun x hx => by
        obtain ⟨t, ht, e⟩ := inR_inv_q809l B x bnd (56 + u) n (by omega) hx
        rw [e]
        have := (hp b).rw (56 + u + t) (by omega)
        rwa [at_add_q809l, Nat.zero_add] at this)
    have u72 : ∀ b, (V b).m.read64 (at_ B 72) = BitVec.ofNat 64 u := fun b => by
      rw [← hu b]
      refine read64_congr_q809l (P := fun x => ¬ InRange (at_ B (56 + u)) i x)
        (fun x hx => (hI b).1.wr.rd x hx) _ (fun t ht hx => ?_)
      obtain ⟨t', ht', e⟩ := inR_inv_q809l B _ bnd (56 + u) i (by omega) hx
      rw [at_add_q809l] at e
      have := at_inj B bnd _ _ (by omega) (by omega) e
      omega
    refine kldrX hR 0x10062f0#64 0x10062f4#64 0x52f0 12#5 21#5 0x48#64 (at_ B 72)
      (fun _ => BitVec.ofNat 64 u) (by decide +kernel) (fun b => cd b i (by omega) _ (hI b).1)
      (hra _ (by decide)) rfl rfl (fun b => by rw [(hr b).1]; rfl)
      (fun b => canRead_rw_q809l ((hI b).1.rwAt (hp b) 72 8 (by omega))) u72 ?_
    refine kldrbP hR 0x10062f4#64 0x10062f8#64 0x52f4 13#5 10#5 1#64 (at_ src i)
      (fun b => (m0 b).read8 (at_ src i)) (by decide +kernel)
      (fun b => by rw [setR_m]; exact cd b i (by omega) _ (hI b).1) (hra _ (by decide)) rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, set, if_false]; exact (hr b).2.1)
      (fun b => by rw [setR_m]; exact ((hI b).1.readSrc (hp b) (by omega) i (by omega)).2)
      (fun b => by rw [setR_m]; exact ((hI b).1.readSrc (hp b) (by omega) i (by omega)).1) ?_
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b =>
        setR (setR (setR (V b) 12#5 (BitVec.ofNat 64 u)) 10#5 (at_ src i + 1#64)) 13#5
          (((m0 b).read8 (at_ src i)).zeroExtend 64) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b)
        (setR (setR (setR (V b) 12#5 (BitVec.ofNat 64 u)) 10#5 (at_ src i + 1#64)) 13#5
          (((m0 b).read8 (at_ src i)).zeroExtend 64)) 0x10062f8#64)
        = (fun b => mk (E b) (V1 b) 0x10062f8#64) from by funext b; rw [hV1]]
    have V1m : ∀ b, (V1 b).m = (V b).m := fun b => by rw [hV1]; rfl
    obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b =>
        setPs (setR (V1 b) 11#5 (BitVec.ofNat 64 (c - (i + 1))))
          (cmpf (BitVec.ofNat 64 (c - i)) 1#64) := ⟨_, rfl⟩
    refine kpure_q809l hR V2 0x10062f8#64 0x10062fc#64 0x52f8
      (.addSubImm .W64 .SUBS (.gpr 11#5) (.gpr 11#5) 0x001#12 false) (by decide +kernel)
      (fun b => by rw [V1m]; exact cd b i (by omega) _ (hI b).1) (hra _ (by decide))
      (fun b => by
        have e : (V1 b).r 11#5 = BitVec.ofNat 64 (c - i) := by
          rw [hV1]
          simp (config := { decide := true }) only [setR_r, set, if_false]
          exact (hr b).2.2.2
        have s : BitVec.ofNat 64 (c - i) - BitVec.zeroExtend 64 (1#12)
            = BitVec.ofNat 64 (c - (i + 1)) := by
          rw [show BitVec.zeroExtend 64 (1#12) = 1#64 from by decide,
            show c - i = c - (i + 1) + 1 from by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _
        rw [ex_subsi _ _ _ _ _ _ (by decide) (by decide), e, s, hV2,
          show BitVec.zeroExtend 64 (1#12) = 1#64 from by decide]
        rfl) ?_
    have V2m : ∀ b, (V2 b).m = (V b).m := fun b => by rw [hV2]; exact V1m b
    have V2r : ∀ b (j : BitVec 5), j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        (V2 b).r j = (V b).r j := fun b j h10 h11 h12 h13 => by
      rw [hV2, hV1]; simp only [setPs_r, setR_r, set, if_neg h10, if_neg h11, if_neg h12, if_neg h13]
    obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => (V b).m.write8 (at_ B (56 + u + i))
        ((m0 b).read8 (at_ src i)) := ⟨_, rfl⟩
    have CM : ∀ b, Copied (m0 b) (M b) B src u (i + 1) := fun b => by
      rw [hM]; exact (hI b).1.succ (hp b) (by omega)
    refine kstrbR hR 0x10062fc#64 0x1006300#64 0x52fc 13#5 9#5 12#5 (at_ B (56 + u + i))
      (fun b => (m0 b).read8 (at_ src i)) M (by decide +kernel)
      (fun b => by rw [V2m]; exact cd b i (by omega) _ (hI b).1) (hra _ (by decide)) rfl rfl rfl
      (fun b => by
        rw [V2r b 9#5 (by decide) (by decide) (by decide) (by decide), (hr b).2.2.1,
          show (V2 b).r 12#5 = BitVec.ofNat 64 u from by rw [hV2, hV1]; rfl, at_add_q809l,
          show 56 + i + u = 56 + u + i from by omega])
      (fun b => by
        rw [show (V2 b).r 13#5 = ((m0 b).read8 (at_ src i)).zeroExtend 64 from by
          rw [hV2, hV1]; rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        have := ((m0 b).read8 (at_ src i)).isLt
        omega)
      (fun b => by rw [V2m]; exact (hI b).1.rwAt (hp b) _ 1 (by omega))
      (fun b => by rw [hM, V2m]) ?_
    have cd1 : ∀ b, Code (M b) := fun b => cd b (i + 1) (by omega) _ (CM b)
    obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b =>
        setR (setM (V2 b) (M b)) 9#5 (at_ B (56 + (i + 1))) := ⟨_, rfl⟩
    refine kpure_q809l hR V3 0x1006300#64 0x1006304#64 0x5300
      (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 0x001#12 false) (by decide +kernel)
      (fun b => cd1 b) (hra _ (by decide))
      (fun b => by
        have x := ex_addi64 (E b) (setM (V2 b) (M b)) 0x1006300#64 0x1006304#64 9#5 9#5 rfl rfl
          (by decide) 0x001#12
        rw [x, hV3]
        have e : (setM (V2 b) (M b)).r 9#5 = at_ B (56 + i) := by
          rw [setM_r, V2r b 9#5 (by decide) (by decide) (by decide) (by decide)]
          exact (hr b).2.2.1
        simp only [e]
        rw [show BitVec.zeroExtend 64 (1#12) = BitVec.ofNat 64 1 from by decide, at_add_q809l,
          Nat.add_assoc]) ?_
    have V3m : ∀ b, (V3 b).m = M b := fun b => by rw [hV3]; rfl
    have z : ∀ b, ConditionHolds .NE (V3 b).ps = decide (i + 1 ≠ c) := fun b => by
      rw [hV3, hV2]
      show (!(cmpf _ _).z) = _
      rw [cmpf_z, ← decide_not, decide_eq_decide]
      refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      · rw [show c - i = 1 from by omega]
    have T3 : ∀ b, Head (V0 b) (V3 b) (V3 b).m := fun b => by
      have t := (hI b).2
      refine ⟨fun j h9 h10 h11 h12 h13 => ?_, ?_, ?_, rfl⟩
      · rw [hV3, setR_r]
        simp only [set, if_neg h9, setM_r]
        rw [V2r b j h10 h11 h12 h13]; exact t.keep j h9 h10 h11 h12 h13
      · rw [hV3, hV2, hV1]; exact t.sp
      · rw [hV3, hV2, hV1]; exact t.v
    refine kpure_q809l hR V3 0x1006304#64 (if decide (i + 1 ≠ c) then 0x10062f0#64 else 0x1006308#64) 0x5304
      (.bCond .NE 0xffffffffffffffec#64) (by decide +kernel)
      (fun b => by rw [V3m]; exact cd1 b) (hra _ (by decide))
      (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (z b) (by
        by_cases h : i + 1 = c <;> simp [h])) ?_
    by_cases h : i + 1 = c
    · simp only [h, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      refine cont V3 (fun b => ⟨M b, h ▸ CM b, ?_⟩)
      rw [← V3m]; exact T3 b
    · simp only [ne_eq, h, not_false_eq_true, decide_true, if_true]
      refine ih (d - 1) (by omega) (i + 1) V3 (by omega) (fun b => ?_)
        (fun b => ⟨by rw [V3m]; exact CM b, T3 b⟩)
      refine ⟨?_, ?_, by rw [hV3]; rfl, ?_⟩
      · rw [hV3, setR_r]
        simp (config := { decide := true }) only [set, if_false, setM_r]
        rw [V2r b _ (by decide) (by decide) (by decide) (by decide)]; exact (hr b).1
      · rw [hV3, setR_r, show at_ src (i + 1) = at_ src i + 1#64 from by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, at_add_q809l]]
        simp (config := { decide := true }) only [set, if_false, setM_r]
        rw [hV2, hV1]; rfl
      · rw [hV3, setR_r]
        simp (config := { decide := true }) only [set, if_false, setM_r]
        rw [hV2]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: execution of `CRYPTO_poly1305_update` (`0x100629c`), on memory
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section Facts
variable {m0 m : Memory} {B x S : BitVec 64} {n : Nat} {r : L5}

theorem Ctx.sub (h : Ctx m0 B x S n r) :
    (S - 96#64).toNat = S.toNat - 96 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using h.lo))]; rfl

/-- Anything the call may write is writable. -/
theorem Ctx.frw (h : Ctx m0 B x S n r) : ∀ a, FU B S a → IsRw m0 a := by
  intro a ha
  have bb := h.bm.bnd
  rcases ha with ha | ha
  · unfold InRange at ha
    rw [toNat_at B 36 (by omega)] at ha
    obtain ⟨j, hj, e⟩ := inR_inv_q809l B a bb 36 44 (by omega) (by
      unfold InRange; rw [toNat_at B 36 (by omega)]; exact ha)
    have := h.rw (36 + j) (by omega)
    rw [at_add_q809l, Nat.zero_add] at this
    rw [e]; exact this
  · have Sl := S.isLt
    have lo := h.lo
    unfold InRange at ha
    have e : a = (S - 96#64) + BitVec.ofNat 64 (a.toNat - (S - 96#64).toNat) := by
      apply BitVec.eq_of_toNat_eq
      have := a.isLt
      have := h.sub
      rw [toNat_add_of_q809l _ _ (by omega)]
      omega
    rw [e]
    exact h.stk _ (by omega)

theorem Ctx.code (h : Ctx m0 B x S n r) (w : Wrote (FU B S) m0 m) : Code m :=
  code_wrote_q809l h.bm.code w h.frw

theorem Ctx.rwB (h : Ctx m0 B x S n r) (w : Wrote (FU B S) m0 m) (c k : Nat) (hc : c + k ≤ 96) :
    RwN m (at_ B c) k := by
  intro j hj
  refine w.isRw ?_
  rw [at_add_q809l]
  have := h.rw (c + j) (by omega)
  rwa [at_add_q809l, Nat.zero_add] at this

theorem Ctx.nF (h : Ctx m0 B x S n r) (c : Nat) (hc : c < 36 ∨ 80 ≤ c ∧ c < 96) :
    ¬ FU B S (at_ B c) := by
  have bb := h.bm.bnd
  rintro (ha | ha)
  · unfold InRange at ha
    rw [toNat_at B 36 (by omega), toNat_at B c (by omega)] at ha
    omega
  · exact h.sB c (by omega) ha

theorem Ctx.low (h : Ctx m0 B x S n r) (w : Wrote (FU B S) m0 m) (c : Nat)
    (hc : c + 4 ≤ 36 ∨ 80 ≤ c ∧ c + 4 ≤ 96) : m.read32 (at_ B c) = m0.read32 (at_ B c) :=
  wrote_read32 w _ (fun i hi => by rw [at_add_q809l]; exact h.nF _ (by omega))

theorem Ctx.blk (h : Ctx m0 B x S n r) (w : Wrote (FU B S) m0 m) : BlkMem m B r := by
  have x := h.bm
  have l : ∀ c, c + 4 ≤ 36 → m.read32 (at_ B c) = m0.read32 (at_ B c) :=
    fun c hc => h.low w c (Or.inl hc)
  exact ⟨x.bnd, w.rwN_q809l x.rw, h.code w, x.rb, (l 0 (by omega)).trans x.m0,
    (l 4 (by omega)).trans x.m4, (l 8 (by omega)).trans x.m8, (l 12 (by omega)).trans x.m12,
    (l 16 (by omega)).trans x.m16, (l 20 (by omega)).trans x.m20, (l 24 (by omega)).trans x.m24,
    (l 28 (by omega)).trans x.m28, (l 32 (by omega)).trans x.m32⟩

theorem Ctx.xnF (h : Ctx m0 B x S n r) (j : Nat) (hj : j < n) : ¬ FU B S (at_ x j) := by
  have bb := h.bm.bnd
  rintro (ha | ha)
  · apply h.xB j hj
    unfold InRange at ha ⊢
    rw [toNat_at B 36 (by omega)] at ha
    rw [toNat_at B 0 (by omega)]
    omega
  · exact h.xS j hj ha

theorem Ctx.xbyte (h : Ctx m0 B x S n r) (w : Wrote (FU B S) m0 m) (j : Nat) (hj : j < n) :
    m.read8 (at_ x j) = m0.read8 (at_ x j) ∧ IsReadable m (at_ x j) :=
  ⟨w.rd _ (h.xnF j hj), readable_congr (w.perm _) (w.vm _) (h.xrd j hj)⟩

/-- Writes inside the struct's `[36, 80)`. -/
theorem Ctx.wsub (h : Ctx m0 B x S n r) {m' : Memory} {c l : Nat} (w : Wrote (InRange (at_ B c) l) m m')
    (h1 : 36 ≤ c) (h2 : c + l ≤ 80) : Wrote (FU B S) m m' := by
  have bb := h.bm.bnd
  refine w.mono (fun a ha => Or.inl ?_)
  unfold InRange at ha ⊢
  rw [toNat_at B c (by omega)] at ha
  rw [toNat_at B 36 (by omega)]
  omega

end Facts

section
variable {E : Bool → State} (hR : Run E s₀) (B x S : BitVec 64) (n : Nat) (r : Bool → L5)
  (m0 : Bool → Memory) (hC : ∀ b, Ctx (m0 b) B x S n (r b)) (V0 : Bool → Vw)
  (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
  (hSS : ∀ b, S.toNat ≤ (s₀ b).sp.toNat)
include hR hC hra hSS

omit hSS in
theorem tal : ((S - 48#64) &&& 0b1111#64) = 0#64 := by
  have h1 := (hC false).al
  have lo := (hC false).lo
  rw [align_iff] at h1
  rw [align_iff, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
  show (S.toNat - 48) % 16 = 0
  omega

/-- The epilogue `0x1006380 … 0x100638c`. -/
theorem epilogue (ret : BitVec 64) (h30 : ∀ b, (V0 b).r 30#5 = ret) (V : Bool → Vw)
    (hV : ∀ b, Live B S m0 V0 (V b) b)
    (cont : ∀ W : Bool → Vw, (∀ b, Final S V0 (W b) b ∧ (W b).m = (V b).m) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006380#64) Q := by
  have al := tal hR B x S n r m0 hC hra
  have lo := (hC false).lo
  have Sl := S.isLt
  have Tn : (S - 48#64).toNat = S.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have TS : S - 48#64 + 48#64 = S := BitVec.sub_add_cancel _ _
  have T96 : S - 48#64 = (S - 96#64) + BitVec.ofNat 64 48 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_q809l _ _ (by rw [(hC false).sub]; omega), (hC false).sub, Tn]; omega
  have cd : ∀ b, Code (V b).m := fun b => (hC b).code (hV b).wr
  have crd : ∀ b c, c + 8 ≤ 48 → (V b).m.canRead (at_ (S - 48#64) c) 8 = true := fun b c hc => by
    refine canRead_rw_q809l ((hV b).wr.rwN_q809l (fun j hj => ?_))
    rw [at_add_q809l]
    have := (hC b).stk (48 + (c + j)) (by omega)
    rw [T96]
    show IsRw _ (at_ (S - 96#64 + BitVec.ofNat 64 48) (c + j))
    unfold at_
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e8 : ∀ c : Nat, at_ (S - 48#64) c + 8#64 = at_ (S - 48#64) (c + 8) :=
    fun c => at_add_q809l (S - 48#64) c 8
  have e0 : at_ (S - 48#64) 0 = S - 48#64 := BitVec.add_zero _
  refine kldpX_sp_q809l hR 0x1006380#64 0x1006384#64 0x5380 20#5 19#5 32#64 (at_ (S - 48#64) 32)
    (fun b => (V0 b).r 20#5) (fun b => (V0 b).r 19#5) (by decide +kernel) cd (hra _ (by decide))
    rfl rfl (fun b => by rw [(hV b).sp]; exact al) (fun b => by rw [(hV b).sp]; rfl)
    (fun b => crd b 32 (by omega)) (fun b => by rw [e8]; exact crd b 40 (by omega))
    (fun b => (hV b).saved.s20) (fun b => by rw [e8]; exact (hV b).saved.s19) ?_
  refine kldpX_sp_q809l hR 0x1006384#64 0x1006388#64 0x5384 22#5 21#5 16#64 (at_ (S - 48#64) 16)
    (fun b => (V0 b).r 22#5) (fun b => (V0 b).r 21#5) (by decide +kernel) cd (hra _ (by decide))
    rfl rfl (fun b => by rw [setR_sp, setR_sp, (hV b).sp]; exact al)
    (fun b => by rw [setR_sp, setR_sp, (hV b).sp]; rfl)
    (fun b => crd b 16 (by omega)) (fun b => by rw [e8]; exact crd b 24 (by omega))
    (fun b => (hV b).saved.s22) (fun b => by rw [e8]; exact (hV b).saved.s21) ?_
  refine kldpPost_q809l hR 0x1006388#64 0x100638c#64 0x5388 29#5 30#5 48#64 (S - 48#64)
    (fun b => (V0 b).r 29#5) (fun b => (V0 b).r 30#5) (by decide +kernel) cd (hra _ (by decide))
    rfl rfl al (fun b => by rw [setR_sp, setR_sp, setR_sp, setR_sp]; exact (hV b).sp)
    (fun b => by rw [← e0]; exact crd b 0 (by omega))
    (fun b => by
      rw [show S - 48#64 + 8#64 = at_ (S - 48#64) 8 from rfl]; exact crd b 8 (by omega))
    (fun b => by rw [← e0]; exact (hV b).saved.s29)
    (fun b => by
      rw [show S - 48#64 + 8#64 = at_ (S - 48#64) 8 from rfl]; exact (hV b).saved.s30) ?_
    (hspf := fun b _ => by rw [TS]; exact hSS b)
  obtain ⟨W, hW⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (setSp (setR (setR (setR (setR (V b)
      20#5 ((V0 b).r 20#5)) 19#5 ((V0 b).r 19#5)) 22#5 ((V0 b).r 22#5)) 21#5 ((V0 b).r 21#5))
      (S - 48#64 + 48#64)) 29#5 ((V0 b).r 29#5)) 30#5 ((V0 b).r 30#5) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (setSp (setR (setR (setR (setR (V b)
      20#5 ((V0 b).r 20#5)) 19#5 ((V0 b).r 19#5)) 22#5 ((V0 b).r 22#5)) 21#5 ((V0 b).r 21#5))
      (S - 48#64 + 48#64)) 29#5 ((V0 b).r 29#5)) 30#5 ((V0 b).r 30#5)) 0x100638c#64)
      = (fun b => mk (E b) (W b) 0x100638c#64) from by funext b; rw [hW]]
  have Wm : ∀ b, (W b).m = (V b).m := fun b => by rw [hW]; rfl
  have W30 : ∀ b, (W b).r 30#5 = (V0 b).r 30#5 := fun b => by rw [hW]; rfl
  have F : ∀ b, Final S V0 (W b) b := fun b => by
    refine ⟨fun j h1 => ?_, by rw [hW]; exact TS, by rw [hW]; exact (hV b).v⟩
    rw [hW]
    simp only [setR_r, setSp_r, set]
    by_cases e30 : j = 30#5
    · rw [if_pos e30, e30]
    by_cases e29 : j = 29#5
    · rw [if_neg e30, if_pos e29, e29]
    by_cases e21 : j = 21#5
    · rw [if_neg e30, if_neg e29, if_pos e21, e21]
    by_cases e22 : j = 22#5
    · rw [if_neg e30, if_neg e29, if_neg e21, if_pos e22, e22]
    by_cases e19 : j = 19#5
    · rw [if_neg e30, if_neg e29, if_neg e21, if_neg e22, if_pos e19, e19]
    by_cases e20 : j = 20#5
    · rw [if_neg e30, if_neg e29, if_neg e21, if_neg e22, if_neg e19, if_pos e20, e20]
    rw [if_neg e30, if_neg e29, if_neg e21, if_neg e22, if_neg e19, if_neg e20]
    have n : ∀ c : BitVec 5, j ≠ c → j.toNat ≠ c.toNat := fun c h e => h (BitVec.eq_of_toNat_eq e)
    have a1 : j.toNat ≠ 19 := n 19#5 e19
    have a2 : j.toNat ≠ 20 := n 20#5 e20
    have a3 : j.toNat ≠ 21 := n 21#5 e21
    have a4 : j.toNat ≠ 22 := n 22#5 e22
    have a5 : j.toNat ≠ 29 := n 29#5 e29
    have a6 : j.toNat ≠ 30 := n 30#5 e30
    exact (hV b).hi j (by omega) (by omega) (by omega)
  refine kpure_q809l hR W 0x100638c#64 ret 0x538c (.ret (.gpr 30#5)) (by decide +kernel)
    (fun b => by rw [Wm]; exact cd b) (hra _ (by decide))
    (fun b => by rw [ex_ret_q809l _ _ _ _ (by decide), W30, h30]) ?_
  exact cont W (fun b => ⟨F b, Wm b⟩)

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd2
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: the second half of `update`, from `0x1006338`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem and_15 (n : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0x000000000000000f#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

theorem and_neg16 (n : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 (16 * (n / 16)) := by
  have e : ∀ x : BitVec 64, x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := fun x => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have m : ∀ j : Fin 64, (0xfffffffffffffff0#64).getLsbD j = decide (4 ≤ j.val) := by decide
    rw [BitVec.getLsbD_and, m ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 4
    · have : ¬ 4 ≤ i := by omega
      simp [c, this]
    · have c' : 4 ≤ i := by omega
      rw [show 4 + (i - 4) = i from by omega]
      simp [c, c', hi]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm 16]

theorem ex_movz0 (E : State) (V : Vw) (pc : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mk E V pc)
      = mk E (setR V d 0#64) (pc + 4#64) := by
  have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
  have s : shiftVal .W64 (0#64 : BitVec 64) .LSL 0 = 0#64 := by decide
  simp only [execInstPure, execLogicalShift, z, s, evalLogical, BitVec.or_self]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

theorem Saved.keep {m m' : Memory} {T : BitVec 64} {g : BitVec 5 → BitVec 64}
    {A : BitVec 64 → Prop} (h : Saved m T g) (w : Wrote A m m')
    (d : ∀ c, c < 48 → ¬ A (at_ T c)) : Saved m' T g := by
  have key : ∀ c, c + 8 ≤ 48 → m'.read64 (at_ T c) = m.read64 (at_ T c) := fun c hc =>
    read64_congr_q809l (P := fun x => ¬ A x) (fun x hx => w.rd x hx) _ (fun i hi => by
      rw [at_add_q809l]; exact d _ (by omega))
  exact ⟨(key 0 (by omega)).trans h.s29, (key 8 (by omega)).trans h.s30,
    (key 16 (by omega)).trans h.s22, (key 24 (by omega)).trans h.s21,
    (key 32 (by omega)).trans h.s20, (key 40 (by omega)).trans h.s19⟩

section
variable {E : Bool → State} (hR : Run E s₀) (B x S : BitVec 64) (n : Nat) (r : Bool → L5)
  (m0 : Bool → Memory) (hC : ∀ b, Ctx (m0 b) B x S n (r b)) (V0 : Bool → Vw)
  (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
  (ret : BitVec 64) (h30 : ∀ b, (V0 b).r 30#5 = ret) (hSS : ∀ b, S.toNat ≤ (s₀ b).sp.toNat)
include hR hC hra h30 hSS

omit hR hra h30 hSS in
/-- An address of the save area is on the stack. -/
theorem inSave (c : Nat) (hc : c < 48) : InRange (S - 96#64) 96 (at_ (S - 48#64) c) := by
  have lo := (hC false).lo
  have Sl := S.isLt
  have sub := (hC false).sub
  have e : at_ (S - 48#64) c = (S - 96#64) + BitVec.ofNat 64 (48 + c) := by
    apply BitVec.eq_of_toNat_eq
    have Tn : (S - 48#64).toNat = S.toNat - 48 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
    show (S - 48#64 + BitVec.ofNat 64 c).toNat = _
    rw [toNat_add_of_q809l _ _ (by omega), toNat_add_of_q809l _ _ (by omega), Tn, sub]; omega
  rw [e]
  exact inRange_add _ 96 _ (by omega) (by omega)

omit hR hra h30 hSS in
theorem save_nstruct (c : Nat) (hc : c < 48) (o l : Nat) (h : o + l ≤ 96) :
    ¬ InRange (at_ B o) l (at_ (S - 48#64) c) := by
  intro hx
  have bb := (hC false).bm.bnd
  obtain ⟨j, hj, e⟩ := inR_inv_q809l B _ bb o l h hx
  have s := inSave B x S n r m0 hC c hc
  rw [e] at s
  exact (hC false).sB _ (by omega) s

/-- From `0x100635c`: copy what is left (fewer than 16 bytes) into the buffer. -/
theorem phaseB (off len u : Nat) (hoff : off + len ≤ n) (hlen : len < 16) (h : Bool → L5)
    (buf : Bool → Nat → BitVec 8) (V : Bool → Vw)
    (hV : ∀ b, Mid B x S m0 V0 (V b) b off len (h b) u (buf b))
    (cont : ∀ W : Bool → Vw, (∀ b, Final S V0 (W b) b ∧
        Out B S m0 b (W b).m (h b) (if len = 0 then u else len)
          (if len = 0 then buf b else fun j => (m0 b).read8 (at_ x (off + j)))) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100635c#64) Q := by
  have bb := (hC false).bm.bnd
  have cd : ∀ b, Code (V b).m := fun b => (hC b).code (hV b).wr
  have xlt : len < 2 ^ 64 := by omega
  by_cases hz : len = 0
  · refine kpure_q809l hR V 0x100635c#64 0x1006380#64 0x535c (.cbz .W64 false (.gpr 19#5) 0x24#64)
      (by decide +kernel) cd (hra _ (by decide))
      (fun b => by
        rw [ex_cbz _ _ _ _ _ (by decide) (by rw [(hV b).x19, hz])]
        exact congrArg (mk (E b) (V b))
          (show (0x100635c#64 + 0x24#64 : BitVec 64) = 0x1006380#64 by decide)) ?_
    refine epilogue hR B x S n r m0 hC V0 hra hSS ret h30 V (fun b => (hV b).toLive) (fun W hW => ?_)
    refine cont W (fun b => ⟨(hW b).1, ?_⟩)
    rw [(hW b).2, if_pos hz, if_pos hz]
    exact (hV b).out
  have nz : ∀ b, (V b).r 19#5 ≠ 0#64 := fun b hh => by
    rw [(hV b).x19] at hh
    have := congrArg BitVec.toNat hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt xlt] at this
    exact hz this
  refine kpure_q809l hR V 0x100635c#64 0x1006360#64 0x535c (.cbz .W64 false (.gpr 19#5) 0x24#64)
    (by decide +kernel) cd (hra _ (by decide))
    (fun b => by
      have e : (mk (E b) (V b) 0x100635c#64).readReg .W64 (.gpr 19#5) = (V b).r 19#5 :=
        r64_q809l _ _ _ _ (by decide)
      have c : (((V b).r 19#5 == 0#64) = false) := beq_eq_false_iff_ne.mpr (nz b)
      simp only [execInstPure, e, c, Bool.false_eq_true, if_false]
      rfl) ?_
  refine kpure_q809l hR (fun b => setR (V b) 8#5 0#64) 0x1006360#64 0x1006364#64 0x5360
    (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) (by decide +kernel) cd (hra _ (by decide))
    (fun b => by rw [ex_movz0 _ _ _ _ (by decide)]; rfl) ?_
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setR (setR (V b) 8#5 0#64) 9#5 (at_ B 56) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V1 0x1006364#64 0x1006368#64 0x5364
    (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 21#5) 0x038#12 false) (by decide +kernel)
    (fun b => cd b) (hra _ (by decide))
    (fun b => by
      have h := ex_addi64 (E b) (setR (V b) 8#5 0#64) 0x1006364#64 0x1006368#64 9#5 21#5 rfl rfl
        (by decide) 0x038#12
      rw [h, hV1]
      have e : (setR (V b) 8#5 0#64).r 21#5 = B := by
        rw [setR_r]; simp (config := { decide := true }) only [set, if_false]; exact (hV b).x21
      simp only [e]
      rfl) ?_
  have V1m : ∀ b, (V1 b).m = (V b).m := fun b => by rw [hV1]; rfl
  have V1r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → (V1 b).r j = (V b).r j := fun b j h8 h9 => by
    rw [hV1]; simp only [setR_r, set, if_neg h8, if_neg h9]
  have cp : ∀ b, CopyPre (V b).m B (at_ x off) 0 len := fun b => by
    refine ⟨bb, by omega, (hC b).rwB (hV b).wr 0 96 (by omega), fun j hj => ?_, fun j hj => ?_⟩
    · rw [show at_ (at_ x off) j = at_ x (off + j) from at_add_q809l x off j]
      exact ((hC b).xbyte (hV b).wr _ (by omega)).2
    · rw [show at_ (at_ x off) j = at_ x (off + j) from at_add_q809l x off j]
      exact (hC b).xB _ (by omega)
  refine copy2 hR B (at_ x off) len (by omega) (fun b => (V b).m) cp cd hra V1 (fun W hW => ?_)
    (len - 1) 0 V1 (by omega) (fun b => ?_) (fun b => ?_)
  case refine_2 =>
    refine ⟨by rw [hV1]; rfl, ?_, by rw [hV1]; rfl, ?_⟩
    · rw [V1r b _ (by decide) (by decide)]; exact (hV b).x20
    · rw [V1r b _ (by decide) (by decide)]; exact (hV b).x19
  case refine_3 =>
    rw [V1m]
    exact ⟨Copied.zero _ _ _ _, ⟨fun _ _ _ => rfl, rfl, rfl, V1m b⟩⟩
  -- str x19, [x21, #72]
  have X : ∀ b, Copied (V b).m (W b).m B (at_ x off) 0 len ∧
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → (W b).r j = (V1 b).r j) ∧ (W b).sp = (V1 b).sp ∧
      (W b).v = (V1 b).v := fun b => by
    obtain ⟨m, hc, ht⟩ := hW b
    exact ⟨ht.m ▸ hc, ht.keep, ht.sp, ht.v⟩
  have Wr : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → (W b).r j = (V b).r j :=
    fun b j h8 h9 h10 => ((X b).2.1 j h8 h10).trans (V1r b j h8 h9)
  have wW : ∀ b, Wrote (InRange (at_ B 56) len) (V b).m (W b).m := fun b => (X b).1.wr
  have wF : ∀ b, Wrote (FU B S) (m0 b) (W b).m := fun b =>
    (hV b).wr.trans_q809l ((hC b).wsub (wW b) (by omega) (by omega))
  obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => (W b).m.write64 (at_ B 72)
      (BitVec.ofNat 64 len) := ⟨_, rfl⟩
  have rw72 : ∀ b, RwN (W b).m (at_ B 72) 8 := fun b => (hC b).rwB (wF b) 72 8 (by omega)
  have wM : ∀ b, Wrote (InRange (at_ B 72) 8) (W b).m (M b) := fun b => by
    rw [hM]
    exact Wrote.w64_q809l _ (fun i hi => inRange_add _ 8 i (by rw [toNat_at B 72 (by omega)]; omega) hi)
      (rw72 b)
  refine kstr_q809l hR 0x100637c#64 0x1006380#64 0x537c .X64 (.gpr 19#5) 21#5 72#64 (at_ B 72) _
    (Or.inl rfl) (fun _ => BitVec.ofNat 64 len) M (by decide +kernel)
    (fun b => (hC b).code (wF b)) (hra _ (by decide)) rfl
    (fun b => by rw [Wr b _ (by decide) (by decide) (by decide), (hV b).x21]; rfl)
    (fun b => by
      exact (r64_q809l _ _ _ _ (by decide)).trans
        ((Wr b _ (by decide) (by decide) (by decide)).trans (hV b).x19))
    rw72 (fun b => by rw [hM]; rfl) ?_
  have wFM : ∀ b, Wrote (FU B S) (m0 b) (M b) := fun b =>
    (wF b).trans_q809l ((hC b).wsub (wM b) (by omega) (by omega))
  have live : ∀ b, Live B S m0 V0 (setM (W b) (M b)) b := fun b => by
    refine ⟨?_, ?_, fun j h1 h2 h3 => ?_, wFM b, ?_⟩
    · rw [setM_sp, (X b).2.2.1, hV1]; exact (hV b).sp
    · rw [setM_v, (X b).2.2.2, hV1]; exact (hV b).v
    · have ne : ∀ c : BitVec 5, c.toNat < 23 → j ≠ c := fun c hc e => by rw [e] at h1; omega
      rw [setM_r, Wr b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]
      exact (hV b).hi j h1 h2 h3
    · rw [setM_m]
      refine ((hV b).saved.keep (wW b) (fun c hc => ?_)).keep (wM b) (fun c hc => ?_)
      · exact save_nstruct B x S n r m0 hC c hc 56 len (by omega)
      · exact save_nstruct B x S n r m0 hC c hc 72 8 (by omega)
  refine epilogue hR B x S n r m0 hC V0 hra hSS ret h30 (fun b => setM (W b) (M b)) live (fun Z hZ => ?_)
  refine cont Z (fun b => ⟨(hZ b).1, ?_⟩)
  rw [(hZ b).2, setM_m, if_neg hz, if_neg hz]
  have o := (hV b).out
  have keepR : ∀ c, c + 4 ≤ 56 → (M b).read32 (at_ B c) = (V b).m.read32 (at_ B c) := fun c hc => by
    refine (wrote_read32 (wM b) _ (fun i hi hx => ?_)).trans (wrote_read32 (wW b) _ (fun i hi hx => ?_))
    · unfold InRange at hx
      rw [at_add_q809l, toNat_at B 72 (by omega), toNat_at B _ (by omega)] at hx
      omega
    · unfold InRange at hx
      rw [at_add_q809l, toNat_at B 56 (by omega), toNat_at B _ (by omega)] at hx
      omega
  refine ⟨wFM b, (keepR 36 (by omega)).trans o.m36, (keepR 40 (by omega)).trans o.m40,
    (keepR 44 (by omega)).trans o.m44, (keepR 48 (by omega)).trans o.m48,
    (keepR 52 (by omega)).trans o.m52, by rw [hM]; exact read64_write64_same_q809l _ _ _, fun j hj => ?_⟩
  have e1 : (M b).read8 (at_ B (56 + j)) = (W b).m.read8 (at_ B (56 + j)) := by
    refine (wM b).rd _ (fun hx => ?_)
    unfold InRange at hx
    rw [toNat_at B 72 (by omega), toNat_at B _ (by omega)] at hx
    omega
  rw [e1]
  have c := (X b).1.rd j hj
  rw [Nat.add_zero] at c
  rw [c, show at_ (at_ x off) j = at_ x (off + j) from at_add_q809l x off j]
  exact ((hC b).xbyte (hV b).wr _ (by omega)).1

/-- From `0x1006338`: the whole blocks, then `phaseB`. Needs an empty buffer if there are any. -/
theorem phaseA (off len u : Nat) (hoff : off + len ≤ n) (hu : 16 ≤ len → u = 0) (h : Bool → L5)
    (hh : ∀ b, HB (h b)) (buf : Bool → Nat → BitVec 8) (V : Bool → Vw)
    (hV : ∀ b, Mid B x S m0 V0 (V b) b off len (h b) u (buf b))
    (cont : ∀ W : Bool → Vw, (∀ b, Final S V0 (W b) b ∧
        Out B S m0 b (W b).m (iter (r b) (m0 b) (at_ x off) (h b) (len / 16))
          (if len % 16 = 0 then u else len % 16)
          (if len % 16 = 0 then buf b
            else fun j => (m0 b).read8 (at_ x (off + 16 * (len / 16) + j)))) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006338#64) Q := by
  have bb := (hC false).bm.bnd
  have lo := (hC false).lo
  have Sl := S.isLt
  have cd : ∀ b, Code (V b).m := fun b => (hC b).code (hV b).wr
  have nlt := (hC false).nlt
  have xlt : len < 2 ^ 64 := by omega
  -- cmp x19, #16
  refine kpure_q809l hR (fun b => setPs (V b) (cmpf (BitVec.ofNat 64 len) 16#64)) 0x1006338#64
    0x100633c#64 0x5338 (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0x010#12 false) (by decide +kernel)
    cd (hra _ (by decide))
    (fun b => by
      rw [ex_cmpi_q809l _ _ _ _ _ (by decide), (hV b).x19]; rfl) ?_
  have cc : ∀ b, ConditionHolds .CC (setPs (V b) (cmpf (BitVec.ofNat 64 len) 16#64)).ps
      = decide (len < 16) := fun b => by
    show (!(cmpf _ _).c) = _
    rw [cmpf_c_q809l, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt xlt]
    show (!(decide (16 ≤ len))) = _
    rw [← decide_not, decide_eq_decide]; omega
  by_cases hs : len < 16
  · refine kpure_q809l hR (fun b => setPs (V b) (cmpf (BitVec.ofNat 64 len) 16#64)) 0x100633c#64
      0x100635c#64 0x533c (.bCond .CC 0x20#64) (by decide +kernel) cd (hra _ (by decide))
      (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (cc b) (by simp [hs])) ?_
    have e1 : len % 16 = len := Nat.mod_eq_of_lt hs
    have e2 : len / 16 = 0 := by omega
    refine phaseB hR B x S n r m0 hC V0 hra ret h30 hSS off len u hoff hs h buf _ (fun b => ?_)
      (fun W hW => cont W (fun b => ?_))
    · have o := (hV b).out
      exact { sp := (hV b).sp, v := (hV b).v, hi := (hV b).hi, wr := (hV b).wr,
              saved := (hV b).saved, x19 := (hV b).x19, x20 := (hV b).x20, x21 := (hV b).x21,
              out := o }
    · have := hW b
      rw [e1, e2]
      simp only [Nat.mul_zero, Nat.add_zero]
      exact this
  refine kpure_q809l hR (fun b => setPs (V b) (cmpf (BitVec.ofNat 64 len) 16#64)) 0x100633c#64
    0x1006340#64 0x533c (.bCond .CC 0x20#64) (by decide +kernel) cd (hra _ (by decide))
    (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (cc b) (by simp [hs])) ?_
  have u0 : u = 0 := hu (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = len / 16 - 1 := ⟨_, rfl⟩
  have q16 : 16 * (q + 1) = 16 * (len / 16) := by omega
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setR (setPs (V b)
      (cmpf (BitVec.ofNat 64 len) 16#64)) 22#5 (BitVec.ofNat 64 (16 * (len / 16))) := ⟨_, rfl⟩
  refine kpure_q809l hR V1 0x1006340#64 0x1006344#64 0x5340
    (.logicalImm .W64 .AND (.gpr 22#5) (.gpr 19#5) 0xfffffffffffffff0#64) (by decide +kernel)
    cd (hra _ (by decide))
    (fun b => by
      have h := ex_andi64 (E b) (setPs (V b) (cmpf (BitVec.ofNat 64 len) 16#64)) 0x1006340#64
        0x1006344#64 22#5 19#5 rfl rfl (by decide) 0xfffffffffffffff0#64
      rw [h, hV1, setPs_r, (hV b).x19, and_neg16 _ xlt]) ?_
  have V1m : ∀ b, (V1 b).m = (V b).m := fun b => by rw [hV1]; rfl
  have cd1 : ∀ b, Code (V1 b).m := fun b => by rw [V1m]; exact cd b
  have V1r : ∀ b (j : BitVec 5), j ≠ 22#5 → (V1 b).r j = (V b).r j := fun b j h => by
    rw [hV1]; simp only [setR_r, set, if_neg h]; rfl
  refine kpure_q809l hR (fun b => setR (V1 b) 0#5 B) 0x1006344#64 0x1006348#64 0x5344
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) (by decide +kernel)
    cd1 (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), V1r b _ (by decide), (hV b).x21]; rfl) ?_
  refine kpure_q809l hR (fun b => setR (setR (V1 b) 0#5 B) 1#5 (at_ x off)) 0x1006348#64 0x100634c#64
    0x5348 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by decide +kernel)
    cd1 (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide)]
      simp (config := { decide := true }) only [setR_r, set, if_false]
      rw [V1r b _ (by decide), (hV b).x20]; rfl) ?_
  obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b =>
      setR (setR (setR (V1 b) 0#5 B) 1#5 (at_ x off)) 2#5 (BitVec.ofNat 64 (16 * (q + 1))) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V2 0x100634c#64 0x1006350#64 0x534c
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0) (by decide +kernel)
    cd1 (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV2, q16]
      simp (config := { decide := true }) only [setR_r, set, if_false]
      rw [show (V1 b).r 22#5 = BitVec.ofNat 64 (16 * (len / 16)) from by rw [hV1]; rfl]
      rfl) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => setR (V2 b) 30#5 0x1006354#64 := ⟨_, rfl⟩
  have V2m : ∀ b, (V2 b).m = (V b).m := fun b => by rw [hV2]; exact V1m b
  refine kpure_q809l hR V3 0x1006350#64 0x1006390#64 0x5350 (.bl 0x40#64) (by decide +kernel)
    (fun b => by rw [V2m]; exact cd b) (hra _ (by decide))
    (fun b => by
      rw [ex_bl, hV3, show (0x1006350#64 + 4#64 : BitVec 64) = 0x1006354#64 by decide]
      exact congrArg (mk (E b) _)
        (show (0x1006350#64 + 0x40#64 : BitVec 64) = 0x1006390#64 by decide)) ?_
  have V3m : ∀ b, (V3 b).m = (V b).m := fun b => by rw [hV3]; exact V2m b
  have V3sp : ∀ b, (V3 b).sp = S - 48#64 := fun b => by rw [hV3, hV2, hV1]; exact (hV b).sp
  have V3r : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 22#5 → j ≠ 30#5 →
      (V3 b).r j = (V b).r j := fun b j h0 h1 h2 h22 h30 => by
    rw [hV3, hV2]
    simp only [setR_r, set, if_neg h30, if_neg h2, if_neg h1, if_neg h0]
    exact V1r b j h22
  -- the stack of the callee
  have Tn : (S - 48#64).toNat = S.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have UU : (S - 48#64) - 0x30#64 = S - 96#64 := by
    rw [BitVec.sub_sub]; rfl
  have stkF : ∀ a, Stk (S - 48#64) a → InRange (S - 96#64) 96 a := fun a ha => by
    unfold Stk InRange at ha
    rw [UU] at ha
    unfold InRange
    omega
  have saveStk : ∀ c, c < 48 → ¬ Stk (S - 48#64) (at_ (S - 48#64) c) := fun c hc ha => by
    unfold Stk InRange at ha
    have s96 := (hC false).sub
    have e : (at_ (S - 48#64) c).toNat = S.toNat - 48 + c := by
      show (S - 48#64 + BitVec.ofNat 64 c).toNat = _
      rw [toNat_add_of_q809l _ _ (by omega), Tn]
    rw [UU, e, s96] at ha
    omega
  have ci : ∀ b, CallIn (V3 b) B (at_ x off) q (h b) (r b) := fun b => by
    have o := (hV b).out
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh b⟩
    · rw [hV3, hV2]; rfl
    · rw [hV3, hV2]; rfl
    · rw [hV3, hV2]; rfl
    · rw [V3sp]; exact tal hR B x S n r m0 hC hra
    · rw [V3sp, Tn]; omega
    · rw [V3sp, V3m, UU]
      exact (hV b).wr.rwN_q809l (fun j hj => (hC b).stk j (by omega))
    · rw [V3m]; exact (hC b).blk (hV b).wr
    · intro i hi hs
      rw [V3sp] at hs
      exact (hC b).sB i hi (stkF _ hs)
    · intro i hi hs
      rw [V3sp, show at_ (at_ x off) i = at_ x (off + i) from at_add_q809l x off i] at hs
      exact (hC b).xS _ (by omega) (stkF _ hs)
    · rw [V3m]
      refine ⟨fun j hj => ?_, fun j hj hx => ?_⟩
      · rw [show at_ (at_ x off) j = at_ x (off + j) from at_add_q809l x off j]
        exact ((hC b).xbyte (hV b).wr _ (by omega)).2
      · rw [show at_ (at_ x off) j = at_ x (off + j) from at_add_q809l x off j] at hx
        unfold HS InRange at hx
        refine (hC b).xB (off + j) (by omega) ?_
        unfold InRange
        rw [toNat_at B 36 (by omega)] at hx
        rw [toNat_at B 0 (by omega)]
        omega
    · rw [V3m]; exact o.m36
    · rw [V3m]; exact o.m40
    · rw [V3m]; exact o.m44
    · rw [V3m]; exact o.m48
    · rw [V3m]; exact o.m52
  refine blkCall hR B (at_ x off) (S - 48#64) 0x1006354#64 r h q (by omega) V3 ci V3sp
    (fun b => by rw [hV3]; rfl) hra (fun W hW => ?_)
  have wc : ∀ b, Wrote (fun a => HS B a ∨ Stk (S - 48#64) a) (V b).m (W b).m := fun b => by
    have := (hW b).wr
    rwa [V3sp, V3m] at this
  have wF : ∀ b, Wrote (FU B S) (m0 b) (W b).m := fun b => by
    refine (hV b).wr.trans_q809l ((wc b).mono (fun a ha => ?_))
    rcases ha with ha | ha
    · refine Or.inl ?_
      unfold HS InRange at ha
      unfold InRange
      omega
    · exact Or.inr (stkF a ha)
  have cdW : ∀ b, Code (W b).m := fun b => (hC b).code (wF b)
  have Wr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 22#5 → j ≠ 30#5 → (W b).r j = (V b).r j :=
    fun b j hj h22 h30 => by
      have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
      rw [(hW b).keep j hj]
      exact V3r b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) h22 h30
  have W22 : ∀ b, (W b).r 22#5 = BitVec.ofNat 64 (16 * (len / 16)) := fun b => by
    rw [(hW b).keep _ (by decide), hV3, hV2, hV1]; rfl
  -- add x20, x20, x22 ; and x19, x19, #0xf
  obtain ⟨W1, hW1⟩ : ∃ W1 : Bool → Vw, W1 = fun b =>
      setR (W b) 20#5 (at_ x (off + 16 * (len / 16))) := ⟨_, rfl⟩
  refine kpure_q809l hR W1 0x1006354#64 0x1006358#64 0x5354
    (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 20#5) (.gpr 22#5) .LSL 0) (by decide +kernel)
    cdW (hra _ (by decide))
    (fun b => by
      have h := ex_add64 (E b) (W b) 0x1006354#64 0x1006358#64 20#5 20#5 22#5 rfl rfl rfl (by decide)
      rw [h, hW1, Wr b 20#5 (by decide) (by decide) (by decide), (hV b).x20, W22, at_add_q809l]) ?_
  obtain ⟨W2, hW2⟩ : ∃ W2 : Bool → Vw, W2 = fun b =>
      setR (W1 b) 19#5 (BitVec.ofNat 64 (len % 16)) := ⟨_, rfl⟩
  have W1m : ∀ b, (W1 b).m = (W b).m := fun b => by rw [hW1]; rfl
  refine kpure_q809l hR W2 0x1006358#64 0x100635c#64 0x5358
    (.logicalImm .W64 .AND (.gpr 19#5) (.gpr 19#5) 0x000000000000000f#64) (by decide +kernel)
    (fun b => by rw [W1m]; exact cdW b) (hra _ (by decide))
    (fun b => by
      have h := ex_andi64 (E b) (W1 b) 0x1006358#64 0x100635c#64 19#5 19#5 rfl rfl (by decide)
        0x000000000000000f#64
      have e : (W1 b).r 19#5 = BitVec.ofNat 64 len := by
        rw [hW1, setR_r]
        simp (config := { decide := true }) only [set, if_false]
        rw [Wr b 19#5 (by decide) (by decide) (by decide), (hV b).x19]
      rw [h, hW2, e, and_15 _ xlt]) ?_
  have W2m : ∀ b, (W2 b).m = (W b).m := fun b => by rw [hW2]; exact W1m b
  have W2r : ∀ b (j : BitVec 5), j ≠ 19#5 → j ≠ 20#5 → (W2 b).r j = (W b).r j := fun b j h1 h2 => by
    rw [hW2, hW1]; simp only [setR_r, set, if_neg h1, if_neg h2]
  have it : ∀ b, iter (r b) (V3 b).m (at_ x off) (h b) (q + 1)
      = iter (r b) (m0 b) (at_ x off) (h b) (len / 16) := fun b => by
    rw [show q + 1 = len / 16 from by omega, V3m]
    refine iter_congr _ _ _ _ _ _ (fun c hc => wrote_read32 (hV b).wr _ (fun i hi => ?_))
    rw [show at_ (at_ x off) c + BitVec.ofNat 64 i = at_ x (off + c + i) from by
      rw [at_add_q809l (at_ x off) c i, show at_ (at_ x off) (c + i) = at_ x (off + (c + i)) from
        at_add_q809l x off (c + i), Nat.add_assoc]]
    exact (hC b).xnF _ (by omega)
  have mid : ∀ b, Mid B x S m0 V0 (W2 b) b (off + 16 * (len / 16)) (len % 16)
      (iter (r b) (m0 b) (at_ x off) (h b) (len / 16)) 0 (buf b) := fun b => by
    have w := hW b
    have sv : Saved (W b).m (S - 48#64) (V0 b).r :=
      (hV b).saved.keep (wc b) (fun c hc ha => by
        rcases ha with ha | ha
        · exact save_nstruct B x S n r m0 hC c hc 36 20 (by omega) ha
        · exact saveStk c hc ha)
    have hu72 : (W b).m.read64 (at_ B 72) = BitVec.ofNat 64 0 := by
      rw [← u0, ← (hV b).out.used]
      refine read64_congr_q809l (P := fun a => ¬ (HS B a ∨ Stk (S - 48#64) a))
        (fun a ha => (wc b).rd a ha) _ (fun i hi ha => ?_)
      rw [at_add_q809l] at ha
      rcases ha with ha | ha
      · unfold HS InRange at ha
        rw [toNat_at B 36 (by omega), toNat_at B _ (by omega)] at ha
        omega
      · exact (hC b).sB (72 + i) (by omega) (stkF _ ha)
    refine
      { sp := by rw [hW2, hW1]; show (W b).sp = _; rw [w.sp, V3sp]
        v := by rw [hW2, hW1]; show (W b).v = _; rw [w.v, hV3, hV2, hV1]; exact (hV b).v
        hi := fun j h1 h2 h3 => ?_
        wr := by rw [W2m]; exact wF b
        saved := by rw [W2m]; exact sv
        x19 := by rw [hW2]; rfl
        x20 := by rw [hW2, hW1]; rfl
        x21 := ?_
        out := ?_ }
    · have ne : ∀ c : BitVec 5, c.toNat < 23 → j ≠ c := fun c hc e => by rw [e] at h1; omega
      rw [W2r b j (ne _ (by decide)) (ne _ (by decide)),
        Wr b j (by omega) (ne _ (by decide)) (fun e => h3 (by rw [e]; rfl))]
      exact (hV b).hi j h1 h2 h3
    · rw [W2r b _ (by decide) (by decide), Wr b _ (by decide) (by decide) (by decide)]
      exact (hV b).x21
    · rw [W2m]
      exact ⟨wF b, it b ▸ w.m36, it b ▸ w.m40, it b ▸ w.m44, it b ▸ w.m48, it b ▸ w.m52, hu72,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  refine phaseB hR B x S n r m0 hC V0 hra ret h30 hSS (off + 16 * (len / 16)) (len % 16) 0 (by omega)
    (Nat.mod_lt _ (by omega)) (fun b => iter (r b) (m0 b) (at_ x off) (h b) (len / 16)) buf W2 mid
    (fun Z hZ => cont Z (fun b => ?_))
  have := hZ b
  rw [u0]
  exact this

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd3
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: all of `CRYPTO_poly1305_update`, on memory
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_csel (E : State) (V : Vw) (pc : BitVec 64) (d n m : BitVec 5) (c : CondCode) (h : Bool)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (hc : ConditionHolds c V.ps = h) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) (mk E V pc)
      = mk E (setR V d (if h then V.r n else V.r m)) (pc + 4#64) := by
  have hc' : ConditionHolds c (mk E V pc).pstate = h := hc
  simp only [execInstPure, execCondSelect, hc', r64_q809l E V pc n hn, r64_q809l E V pc m hm]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

theorem rbytes_get (m : Memory) (a : BitVec 64) (l j : Nat) (h : j < l) :
    (ChachaPolyCt.readBytes m a l).getD j 0 = m.read8 (at_ a j) := by
  unfold ChachaPolyCt.readBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem rbytes_ext {m m' : Memory} {a a' : BitVec 64} {l : Nat}
    (h : ∀ j, j < l → m.read8 (at_ a j) = m'.read8 (at_ a' j)) :
    ChachaPolyCt.readBytes m a l = ChachaPolyCt.readBytes m' a' l := by
  unfold ChachaPolyCt.readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem x21_val (q : BitVec 64) :
    q + (zx (0#32 - lo32 q) &&& 0x000000000000003f#64) = q + BitVec.ofNat 64 (off q) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have e : (zx (0#32 - lo32 q) &&& 0x000000000000003f#64).toNat
      = (zx (0#32 - lo32 q)).toNat % 2 ^ 6 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [e, toNat_zx, BitVec.toNat_sub, toNat_lo32]
  unfold off
  simp only [BitVec.toNat_ofNat]
  omega

theorem stream_len (m : Memory) (B x : BitVec 64) (u n : Nat) : (stream m B x u n).length = u + n := by
  simp [stream, bytes_length]

theorem upd_of_out {B x S : BitVec 64} {n u u' : Nat} {r h h' : L5} {m0 : Bool → Memory} {b : Bool}
    {m' : Memory} {buf : Nat → BitVec 8} (o : Out B S m0 b m' h' u' buf) (hb : HB h')
    (hu : u' = (u + n) % 16)
    (hbuf : ∀ j, j < u' → buf j = (stream (m0 b) B x u n).getD ((u + n) / 16 * 16 + j) 0)
    (ha : lv h' % p1305
      = accumulate (lv r) (lv h) ((stream (m0 b) B x u n).take ((u + n) / 16 * 16)) % p1305) :
    Upd B x S n u r h (m0 b) m' := by
  refine ⟨h', hb, o.wr, o.m36, o.m40, o.m44, o.m48, o.m52, hu ▸ o.used, ?_, ha⟩
  apply List.ext_getElem
  · rw [bytes_length, List.length_drop, stream_len]; omega
  · intro j h1 h2
    rw [bytes_length] at h1
    have h1' : j < u' := by omega
    have e : (ChachaPolyCt.readBytes m' (at_ B 56) ((u + n) % 16))[j]'(by
        rw [bytes_length]; exact h1) = m'.read8 (at_ (at_ B 56) j) := by
      simp [ChachaPolyCt.readBytes, at_]
    rw [e, show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j, o.buf j h1', hbuf j h1',
      List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        rw [stream_len]; omega)]
    rfl

section
variable {E : Bool → State} (hR : Run E s₀) (q x S : BitVec 64) (n u : Nat) (r h : Bool → L5)
  (V0 : Bool → Vw) (hC : ∀ b, Ctx (V0 b).m (at_ q (off q)) x S n (r b))
  (hV : ∀ b, Entry (V0 b) q x S n u (h b))
  (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
  (ret : BitVec 64) (h30 : ∀ b, (V0 b).r 30#5 = ret)
include hR hC hV hra h30

set_option maxHeartbeats 4000000 in
theorem updExec (cont : ∀ W : Bool → Vw, (∀ b, Final S V0 (W b) b ∧
      Upd (at_ q (off q)) x S n u (r b) (h b) (V0 b).m (W b).m) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V0 b) 0x100629c#64) Q := by
  suffices key : (∀ b, S.toNat ≤ (s₀ b).sp.toNat) →
      Reach k s₀ (fun b => mk (E b) (V0 b) 0x100629c#64) Q by
    intro h0
    exact key (fun b => by have := h0 b; rw [show (mk (E b) (V0 b) 0x100629c#64).sp = S from (hV b).sp] at this; exact this) h0
  intro hSS
  obtain ⟨B, hB⟩ : ∃ B, B = at_ q (off q) := ⟨_, rfl⟩
  rw [← hB] at hC cont
  have bb : B.toNat + 96 < 2 ^ 64 := (hC false).bm.bnd
  have lo : 96 ≤ S.toNat := (hC false).lo
  have Sl := S.isLt
  have nlt : n < 2 ^ 64 := (hC false).nlt
  have ult : u < 16 := (hV false).ult
  have al0 : (S &&& 0b1111#64) = 0#64 := (hC false).al
  have cd0 : ∀ b, Code (V0 b).m := fun b => (hC b).bm.code
  have hh : ∀ b, HB (h b) := fun b => (hV b).hb
  have m36 : ∀ b, (V0 b).m.read32 (at_ B 36) = BitVec.ofNat 32 (h b).l0 := hB ▸ fun b => (hV b).m36
  have m40 : ∀ b, (V0 b).m.read32 (at_ B 40) = BitVec.ofNat 32 (h b).l1 := hB ▸ fun b => (hV b).m40
  have m44 : ∀ b, (V0 b).m.read32 (at_ B 44) = BitVec.ofNat 32 (h b).l2 := hB ▸ fun b => (hV b).m44
  have m48 : ∀ b, (V0 b).m.read32 (at_ B 48) = BitVec.ofNat 32 (h b).l3 := hB ▸ fun b => (hV b).m48
  have m52 : ∀ b, (V0 b).m.read32 (at_ B 52) = BitVec.ofNat 32 (h b).l4 := hB ▸ fun b => (hV b).m52
  have m72 : ∀ b, (V0 b).m.read64 (at_ B 72) = BitVec.ofNat 64 u := hB ▸ fun b => (hV b).used
  by_cases hn0 : n = 0
  · refine kpure_q809l hR V0 0x100629c#64 0x100638c#64 0x529c (.cbz .W64 false (.gpr 2#5) 0xf0#64)
      (by decide +kernel) cd0 (hra _ (by decide))
      (fun b => by
        rw [ex_cbz _ _ _ _ _ (by decide) (by rw [(hV b).x2, hn0])]
        exact congrArg (mk (E b) (V0 b))
          (show (0x100629c#64 + 0xf0#64 : BitVec 64) = 0x100638c#64 by decide)) ?_
    refine kpure_q809l hR V0 0x100638c#64 ret 0x538c (.ret (.gpr 30#5)) (by decide +kernel) cd0
      (hra _ (by decide)) (fun b => by rw [ex_ret_q809l _ _ _ _ (by decide), h30]) ?_
    refine cont V0 (fun b => ⟨⟨fun _ _ => rfl, (hV b).sp, rfl⟩, ?_⟩)
    have e0 : (u + n) / 16 * 16 = 0 := by omega
    refine ⟨h b, hh b, Wrote.refl_q809l _ _, m36 b, m40 b, m44 b, m48 b, m52 b, ?_, ?_, ?_⟩
    · rw [show (u + n) % 16 = u by omega]; exact m72 b
    · rw [e0, show (u + n) % 16 = u by omega, List.drop_zero]
      unfold stream
      rw [hn0]
      simp [ChachaPolyCt.readBytes]
    · rw [e0, List.take_zero]; rfl
  have nz : ∀ b, ((V0 b).r 2#5 == 0#64) = false := fun b => by
    rw [(hV b).x2, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nlt] at this
    exact hn0 this
  refine kpure_q809l hR V0 0x100629c#64 0x10062a0#64 0x529c (.cbz .W64 false (.gpr 2#5) 0xf0#64)
    (by decide +kernel) cd0 (hra _ (by decide))
    (fun b => by
      have e : (mk (E b) (V0 b) 0x100629c#64).readReg .W64 (.gpr 2#5) = (V0 b).r 2#5 :=
        r64_q809l _ _ _ _ (by decide)
      simp only [execInstPure, e, nz b, Bool.false_eq_true, if_false]
      rfl) ?_
  -- the prologue
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = S - 48#64 := ⟨_, rfl⟩
  have Tn : T.toNat = S.toNat - 48 := by
    rw [hT, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have al : (T &&& 0b1111#64) = 0#64 := hT ▸ tal hR B x S n r (fun b => (V0 b).m) hC hra
  have stkrw : ∀ b c, c + 8 ≤ 48 → RwN (V0 b).m (at_ T c) 8 := fun b c hc j hj => by
    have e : at_ T c + BitVec.ofNat 64 j = (S - 96#64) + BitVec.ofNat 64 (48 + c + j) := by
      apply BitVec.eq_of_toNat_eq
      have s96 := (hC b).sub
      rw [at_add_q809l]
      show (T + BitVec.ofNat 64 (c + j)).toNat = _
      rw [toNat_add_of_q809l _ _ (by omega), toNat_add_of_q809l _ _ (by omega), Tn, s96]
      omega
    rw [e]
    exact (hC b).stk _ (by omega)
  have saveF : ∀ c, c + 8 ≤ 48 → InSet (FU B S) (at_ T c) 8 := fun c hc j hj => by
    refine Or.inr ?_
    rw [at_add_q809l, hT]
    exact inSave B x S n r (fun b => (V0 b).m) hC _ (by omega)
  have e8 : ∀ c : Nat, at_ T c + 8#64 = at_ T (c + 8) := fun c => at_add_q809l T c 8
  have e0 : at_ T 0 = T := BitVec.add_zero _
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b =>
      ((V0 b).m.write64 (at_ T 0) ((V0 b).r 29#5)).write64 (at_ T 0 + 8#64) ret := ⟨_, rfl⟩
  refine kstpPre hR 0x10062a0#64 0x10062a4#64 0x52a0 29#5 30#5 0xffffffffffffffd0#64 (at_ T 0)
    (fun b => (V0 b).r 29#5) (fun _ => ret) M1 (by decide +kernel) cd0 (hra _ (by decide)) rfl rfl
    (fun b => by rw [(hV b).sp]; exact al0)
    (fun b => by
      rw [(hV b).sp, e0, hT, BitVec.sub_eq_add_neg]
      exact congrArg (S + ·) (by decide))
    (fun _ => rfl) h30 (fun b => stkrw b 0 (by omega))
    (fun b => by rw [e8]; exact stkrw b 8 (by omega))
    (fun b => by rw [hM1]) ?_ (hspf := fun b _ => by rw [e0]; have := hSS b; omega)
  have w1 : ∀ b, Wrote (FU B S) (V0 b).m (M1 b) := fun b => by
    rw [hM1]; simp only [e8]
    exact (Wrote.w64_q809l _ (saveF 0 (by omega)) (stkrw b 0 (by omega))).trans_q809l
      (Wrote.w64_q809l _ (saveF 8 (by omega)) (rwN_write64_q809l _ _ (stkrw b 8 (by omega))))
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b =>
      setR (setSp (setM (V0 b) (M1 b)) (at_ T 0)) 8#5 (zx (0#32 - lo32 q)) := ⟨_, rfl⟩
  have V1m : ∀ b, (V1 b).m = M1 b := fun b => by rw [hV1]; rfl
  have V1sp : ∀ b, (V1 b).sp = T := fun b => by rw [hV1]; exact e0
  have V1r : ∀ b (j : BitVec 5), j ≠ 8#5 → (V1 b).r j = (V0 b).r j := fun b j hj => by
    rw [hV1]; simp only [setR_r, set, if_neg hj]; rfl
  refine kpure_q809l hR V1 0x10062a4#64 0x10062a8#64 0x52a4
    (.addSubShift .W32 .SUB (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0) (by decide +kernel)
    (fun b => (hC b).code (w1 b)) (hra _ (by decide))
    (fun b => by
      have h := ex_neg32 (E b) (setSp (setM (V0 b) (M1 b)) (at_ T 0)) 0x10062a4#64 0x10062a8#64
        8#5 0#5 rfl rfl (by decide)
      rw [h, hV1, show (setSp (setM (V0 b) (M1 b)) (at_ T 0)).r 0#5 = q from (hV b).x0]) ?_
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b =>
      ((M1 b).write64 (at_ T 16) ((V0 b).r 22#5)).write64 (at_ T 16 + 8#64) ((V0 b).r 21#5) :=
    ⟨_, rfl⟩
  have w2 : ∀ b, Wrote (FU B S) (V0 b).m (M2 b) := fun b => by
    rw [hM2]; simp only [e8]
    exact (w1 b).trans_q809l ((Wrote.w64_q809l _ (saveF 16 (by omega)) ((w1 b).rwN_q809l (stkrw b 16 (by omega)))).trans_q809l
      (Wrote.w64_q809l _ (saveF 24 (by omega)) (rwN_write64_q809l _ _ ((w1 b).rwN_q809l (stkrw b 24 (by omega))))))
  refine kstpX_sp hR 0x10062a8#64 0x10062ac#64 0x52a8 22#5 21#5 16#64 (at_ T 16)
    (fun b => (V0 b).r 22#5) (fun b => (V0 b).r 21#5) M2 (by decide +kernel)
    (fun b => by rw [V1m]; exact (hC b).code (w1 b)) (hra _ (by decide)) rfl rfl
    (fun b => by rw [V1sp]; exact al) (fun b => by rw [V1sp]; rfl)
    (fun b => V1r b _ (by decide)) (fun b => V1r b _ (by decide))
    (fun b => by rw [V1m]; exact (w1 b).rwN_q809l (stkrw b 16 (by omega)))
    (fun b => by rw [V1m, e8]; exact (w1 b).rwN_q809l (stkrw b 24 (by omega)))
    (fun b => by rw [hM2, V1m]) ?_
  obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => setR (setM (V1 b) (M2 b)) 29#5 T := ⟨_, rfl⟩
  refine kpure_q809l hR V2 0x10062ac#64 0x10062b0#64 0x52ac
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) (by decide +kernel)
    (fun b => (hC b).code (w2 b)) (hra _ (by decide))
    (fun b => by
      have rs : (mk (E b) (setM (V1 b) (M2 b)) 0x10062ac#64).readReg .W64 .sp = T := V1sp b
      simp only [execInstPure, execAddSubImm, rs, evalAddSub, Bool.false_eq_true, if_false, addc64]
      rw [show T + BitVec.zeroExtend 64 (0x000#12) = T from BitVec.add_zero _, hV2]
      exact w64 (E b) (setM (V1 b) (M2 b)) 0x10062ac#64 0x10062b0#64 29#5 T (by decide)
        (by decide)) ?_
  have V2m : ∀ b, (V2 b).m = M2 b := fun b => by rw [hV2]; rfl
  have V2sp : ∀ b, (V2 b).sp = T := fun b => by rw [hV2]; exact V1sp b
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = zx (0#32 - lo32 q) &&& 0x000000000000003f#64 := ⟨_, rfl⟩
  have qo : q + o = B := by rw [ho, hB]; exact x21_val q
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => setR (V2 b) 8#5 o := ⟨_, rfl⟩
  refine kpure_q809l hR V3 0x10062b0#64 0x10062b4#64 0x52b0
    (.logicalImm .W64 .AND (.gpr 8#5) (.gpr 8#5) 0x000000000000003f#64) (by decide +kernel)
    (fun b => by rw [V2m]; exact (hC b).code (w2 b)) (hra _ (by decide))
    (fun b => by
      have h := ex_andi64 (E b) (V2 b) 0x10062b0#64 0x10062b4#64 8#5 8#5 rfl rfl (by decide)
        0x000000000000003f#64
      have e : (V2 b).r 8#5 = zx (0#32 - lo32 q) := by rw [hV2, hV1]; rfl
      rw [h, hV3, e, ho]) ?_
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b =>
      ((M2 b).write64 (at_ T 32) ((V0 b).r 20#5)).write64 (at_ T 32 + 8#64) ((V0 b).r 19#5) :=
    ⟨_, rfl⟩
  have w3 : ∀ b, Wrote (FU B S) (V0 b).m (M3 b) := fun b => by
    rw [hM3]; simp only [e8]
    exact (w2 b).trans_q809l ((Wrote.w64_q809l _ (saveF 32 (by omega)) ((w2 b).rwN_q809l (stkrw b 32 (by omega)))).trans_q809l
      (Wrote.w64_q809l _ (saveF 40 (by omega)) (rwN_write64_q809l _ _ ((w2 b).rwN_q809l (stkrw b 40 (by omega))))))
  have V3m : ∀ b, (V3 b).m = M2 b := fun b => by rw [hV3]; exact V2m b
  have V3sp : ∀ b, (V3 b).sp = T := fun b => by rw [hV3]; exact V2sp b
  have V3r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 29#5 → (V3 b).r j = (V0 b).r j := fun b j h8 h29 => by
    rw [hV3, hV2]
    simp only [setR_r, setM_r, set, if_neg h8, if_neg h29]
    exact V1r b j h8
  refine kstpX_sp hR 0x10062b4#64 0x10062b8#64 0x52b4 20#5 19#5 32#64 (at_ T 32)
    (fun b => (V0 b).r 20#5) (fun b => (V0 b).r 19#5) M3 (by decide +kernel)
    (fun b => by rw [V3m]; exact (hC b).code (w2 b)) (hra _ (by decide)) rfl rfl
    (fun b => by rw [V3sp]; exact al) (fun b => by rw [V3sp]; rfl)
    (fun b => V3r b _ (by decide) (by decide)) (fun b => V3r b _ (by decide) (by decide))
    (fun b => by rw [V3m]; exact (w2 b).rwN_q809l (stkrw b 32 (by omega)))
    (fun b => by rw [V3m, e8]; exact (w2 b).rwN_q809l (stkrw b 40 (by omega)))
    (fun b => by rw [hM3, V3m]) ?_
  have cd3 : ∀ b, Code (M3 b) := fun b => (hC b).code (w3 b)
  refine kpure_q809l hR (fun b => setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)) 0x10062b8#64
    0x10062bc#64 0x52b8 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0)
    (by decide +kernel) cd3 (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), setM_r, V3r b _ (by decide) (by decide),
        (hV b).x2]
      rfl) ?_
  refine kpure_q809l hR (fun b => setR (setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)) 21#5 B)
    0x10062bc#64 0x10062c0#64 0x52bc (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 0#5) (.gpr 8#5) .LSL 0)
    (by decide +kernel) cd3 (hra _ (by decide))
    (fun b => by
      have h := ex_add64 (E b) (setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)) 0x10062bc#64
        0x10062c0#64 21#5 0#5 8#5 rfl rfl rfl (by decide)
      rw [h]
      have e0' : (setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)).r 0#5 = q := by
        simp (config := { decide := true }) only [setR_r, setM_r, set, if_false]
        rw [V3r b _ (by decide) (by decide), (hV b).x0]
      have e8' : (setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)).r 8#5 = o := by
        simp (config := { decide := true }) only [setR_r, setM_r, set, if_false]
        rw [hV3]; rfl
      rw [e0', e8', qo]) ?_
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b =>
      setR (setR (setR (setM (V3 b) (M3 b)) 19#5 (BitVec.ofNat 64 n)) 21#5 B) 20#5 (at_ x 0) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V4 0x10062c0#64 0x10062c4#64 0x52c0
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) (by decide +kernel) cd3
    (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV4]
      simp (config := { decide := true }) only [setR_r, setM_r, set, if_false]
      rw [V3r b _ (by decide) (by decide), (hV b).x1, show at_ x 0 = x from BitVec.add_zero _]
      rfl) ?_
  have V4m : ∀ b, (V4 b).m = M3 b := fun b => by rw [hV4]; rfl
  have V4sp : ∀ b, (V4 b).sp = T := fun b => by rw [hV4]; exact V3sp b
  have V4v : ∀ b, (V4 b).v = (V0 b).v := fun b => by rw [hV4, hV3, hV2, hV1]; rfl
  have V4r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 29#5 →
      (V4 b).r j = (V0 b).r j := fun b j h8 h19 h20 h21 h29 => by
    rw [hV4]
    simp only [setR_r, setM_r, set, if_neg h20, if_neg h21, if_neg h19]
    exact V3r b j h8 h29
  have saved : ∀ b, Saved (M3 b) T (V0 b).r := fun b => by
    have ap' : ∀ i j : Nat, i + 8 ≤ j ∨ j + 8 ≤ i → i < 48 → j < 48 → Apart (at_ T i) 8 (at_ T j) 8 :=
      fun i j h h1 h2 => ap_q809l T i 8 j 8 h (by omega) (by omega)
    have rd : ∀ (m : Memory) (i j : Nat) (v : BitVec 64), i + 8 ≤ j ∨ j + 8 ≤ i → i < 48 → j < 48 →
        (m.write64 (at_ T j) v).read64 (at_ T i) = m.read64 (at_ T i) :=
      fun m i j v h h1 h2 => read64_write64_apart_q809l _ _ _ _ (ap' i j h h1 h2)
    constructor <;>
    · rw [hM3, hM2, hM1]
      simp only [e8, Nat.zero_add, Nat.reduceAdd]
      simp (disch := omega) only [rd, read64_write64_same_q809l]
      try rw [h30]
  have x21 : ∀ b, (V4 b).r 21#5 = B := fun b => by rw [hV4]; rfl
  have rw4 : ∀ b c k, c + k ≤ 96 → RwN (M3 b) (at_ B c) k := fun b c k hc => (hC b).rwB (w3 b) c k hc
  have low3 : ∀ b, (M3 b).read64 (at_ B 72) = BitVec.ofNat 64 u := fun b => by
    rw [← m72 b]
    refine read64_congr_q809l (P := fun a => ¬ InRange (S - 96#64) 96 a) (fun a ha => ?_) _ (fun i hi => ?_)
    · have : Wrote (InRange (S - 96#64) 96) (V0 b).m (M3 b) := by
        have sF : ∀ c, c + 8 ≤ 48 → InSet (InRange (S - 96#64) 96) (at_ T c) 8 := fun c hc j hj => by
          rw [at_add_q809l, hT]
          exact inSave B x S n r (fun b => (V0 b).m) hC _ (by omega)
        have s1 : Wrote (InRange (S - 96#64) 96) (V0 b).m (M1 b) := by
          rw [hM1]; simp only [e8]
          exact (Wrote.w64_q809l _ (sF 0 (by omega)) (stkrw b 0 (by omega))).trans_q809l
            (Wrote.w64_q809l _ (sF 8 (by omega)) (rwN_write64_q809l _ _ (stkrw b 8 (by omega))))
        have s2 : Wrote (InRange (S - 96#64) 96) (V0 b).m (M2 b) := by
          rw [hM2]; simp only [e8]
          exact s1.trans_q809l ((Wrote.w64_q809l _ (sF 16 (by omega)) (s1.rwN_q809l (stkrw b 16 (by omega)))).trans_q809l
            (Wrote.w64_q809l _ (sF 24 (by omega)) (rwN_write64_q809l _ _ (s1.rwN_q809l (stkrw b 24 (by omega))))))
        rw [hM3]; simp only [e8]
        exact s2.trans_q809l ((Wrote.w64_q809l _ (sF 32 (by omega)) (s2.rwN_q809l (stkrw b 32 (by omega)))).trans_q809l
          (Wrote.w64_q809l _ (sF 40 (by omega)) (rwN_write64_q809l _ _ (s2.rwN_q809l (stkrw b 40 (by omega))))))
      exact this.rd a ha
    · rw [at_add_q809l]; exact (hC b).sB _ (by omega)
  -- ldr x10, [x21, #72]
  refine kldrX hR 0x10062c4#64 0x10062c8#64 0x52c4 10#5 21#5 0x48#64 (at_ B 72)
    (fun _ => BitVec.ofNat 64 u) (by decide +kernel) (fun b => by rw [V4m]; exact cd3 b)
    (hra _ (by decide)) rfl rfl (fun b => by rw [x21]; rfl)
    (fun b => by rw [V4m]; exact canRead_rw_q809l (rw4 b 72 8 (by omega)))
    (fun b => by rw [V4m]; exact low3 b) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => setR (V4 b) 10#5 (BitVec.ofNat 64 u) :=
    ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (V4 b) 10#5 (BitVec.ofNat 64 u)) 0x10062c8#64)
      = (fun b => mk (E b) (V5 b) 0x10062c8#64) from by funext b; rw [hV5]]
  have V5m : ∀ b, (V5 b).m = M3 b := fun b => by rw [hV5]; exact V4m b
  have V5r : ∀ b (j : BitVec 5), j ≠ 10#5 → (V5 b).r j = (V4 b).r j := fun b j hj => by
    rw [hV5]; simp only [setR_r, set, if_neg hj]
  -- the state at `0x1006338` from a memory that has done the first part
  have toMid : ∀ (b : Bool) (W : Vw) (off len u' : Nat) (h' : L5) (buf : Nat → BitVec 8),
      W.sp = T → W.v = (V0 b).v →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → W.r j = (V4 b).r j) →
      W.r 19#5 = BitVec.ofNat 64 len → W.r 20#5 = at_ x off → W.r 21#5 = B →
      Out B S (fun b => (V0 b).m) b W.m h' u' buf → Saved W.m T (V0 b).r →
      Mid B x S (fun b => (V0 b).m) V0 W b off len h' u' buf := by
    intro b W off len u' h' buf hsp hv hhi h19 h20 h21 hout hsv
    refine
      { sp := hT ▸ hsp, v := hv, hi := fun j h1 h2 h3 => ?_, wr := hout.wr, saved := hT ▸ hsv,
        x19 := h19, x20 := h20, x21 := h21, out := hout }
    have ne : ∀ c : BitVec 5, c.toNat < 23 → j ≠ c := fun c hc e => by rw [e] at h1; omega
    rw [hhi j h1 (fun e => h2 (by rw [e]; rfl)) (fun e => h3 (by rw [e]; rfl)), V4r b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)) (fun e => h2 (by rw [e]; rfl))]
  -- what the prologue left of the struct
  have low : ∀ (b : Bool) (c : Nat), 36 ≤ c → c + 4 ≤ 96 →
      (M3 b).read32 (at_ B c) = (V0 b).m.read32 (at_ B c) := fun b c h1 h2 => by
    have sF : ∀ c, c + 8 ≤ 48 → InSet (InRange (S - 96#64) 96) (at_ T c) 8 := fun c hc j hj => by
      rw [at_add_q809l, hT]
      exact inSave B x S n r (fun b => (V0 b).m) hC _ (by omega)
    have s1 : Wrote (InRange (S - 96#64) 96) (V0 b).m (M1 b) := by
      rw [hM1]; simp only [e8]
      exact (Wrote.w64_q809l _ (sF 0 (by omega)) (stkrw b 0 (by omega))).trans_q809l
        (Wrote.w64_q809l _ (sF 8 (by omega)) (rwN_write64_q809l _ _ (stkrw b 8 (by omega))))
    have s2 : Wrote (InRange (S - 96#64) 96) (V0 b).m (M2 b) := by
      rw [hM2]; simp only [e8]
      exact s1.trans_q809l ((Wrote.w64_q809l _ (sF 16 (by omega)) (s1.rwN_q809l (stkrw b 16 (by omega)))).trans_q809l
        (Wrote.w64_q809l _ (sF 24 (by omega)) (rwN_write64_q809l _ _ (s1.rwN_q809l (stkrw b 24 (by omega))))))
    have s3 : Wrote (InRange (S - 96#64) 96) (V0 b).m (M3 b) := by
      rw [hM3]; simp only [e8]
      exact s2.trans_q809l ((Wrote.w64_q809l _ (sF 32 (by omega)) (s2.rwN_q809l (stkrw b 32 (by omega)))).trans_q809l
        (Wrote.w64_q809l _ (sF 40 (by omega)) (rwN_write64_q809l _ _ (s2.rwN_q809l (stkrw b 40 (by omega))))))
    exact wrote_read32 s3 _ (fun i hi => by rw [at_add_q809l]; exact (hC b).sB _ (by omega))
  obtain ⟨buf0, hbuf0⟩ : ∃ f : Bool → Nat → BitVec 8,
      f = fun b j => (V0 b).m.read8 (at_ B (56 + j)) := ⟨_, rfl⟩
  have bufM3 : ∀ b j, j < 16 → (M3 b).read8 (at_ B (56 + j)) = buf0 b j := fun b j hj => by
    have l := low b (52 + 4 * (j / 4) + 4) (by omega) (by omega)
    have byte : ∀ (m : Memory) (a : BitVec 64) (i : Nat), i < 4 →
        m.read8 (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 ((m.read32 a).toNat / 256 ^ i) :=
      fun m a i hi => by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, read32_toNat]
        have h0 := (m.read8 (a + BitVec.ofNat 64 0)).isLt
        have h1 := (m.read8 (a + BitVec.ofNat 64 1)).isLt
        have h2 := (m.read8 (a + BitVec.ofNat 64 2)).isLt
        have h3 := (m.read8 (a + BitVec.ofNat 64 3)).isLt
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega
    have e : at_ B (56 + j) = at_ B (56 + 4 * (j / 4)) + BitVec.ofNat 64 (j % 4) := by
      rw [at_add_q809l]; congr 1; omega
    rw [hbuf0]
    show _ = (V0 b).m.read8 (at_ B (56 + j))
    rw [e, byte _ _ _ (Nat.mod_lt _ (by omega)), byte _ _ _ (Nat.mod_lt _ (by omega)),
      show 56 + 4 * (j / 4) = 52 + 4 * (j / 4) + 4 from by omega, l]
  have out3 : ∀ b, Out B S (fun b => (V0 b).m) b (M3 b) (h b) u (buf0 b) := fun b =>
    ⟨w3 b, (low b 36 (by omega) (by omega)).trans (m36 b),
      (low b 40 (by omega) (by omega)).trans (m40 b), (low b 44 (by omega) (by omega)).trans (m44 b),
      (low b 48 (by omega) (by omega)).trans (m48 b), (low b 52 (by omega) (by omega)).trans (m52 b),
      low3 b, fun j hj => bufM3 b j (by omega)⟩
  have str0 : ∀ b j, j < u → (stream (V0 b).m B x u n).getD j 0 = buf0 b j := fun b j hj => by
    unfold stream
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_length]; exact hj),
      ← List.getD_eq_getElem?_getD, rbytes_get _ _ _ _ hj, show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j, hbuf0]
  have str1 : ∀ b j, j < n → (stream (V0 b).m B x u n).getD (u + j) 0 = (V0 b).m.read8 (at_ x j) :=
    fun b j hj => by
      unfold stream
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_length]; omega),
        bytes_length, show u + j - u = j from by omega, ← List.getD_eq_getElem?_getD,
        rbytes_get _ _ _ _ hj]
  by_cases hu0 : u = 0
  · -- nothing buffered
    refine kpure_q809l hR V5 0x10062c8#64 0x1006338#64 0x52c8 (.cbz .W64 false (.gpr 10#5) 0x70#64)
      (by decide +kernel) (fun b => by rw [V5m]; exact cd3 b) (hra _ (by decide))
      (fun b => by
        rw [ex_cbz _ _ _ _ _ (by decide) (by rw [hV5, hu0]; rfl)]
        exact congrArg (mk (E b) (V5 b))
          (show (0x10062c8#64 + 0x70#64 : BitVec 64) = 0x1006338#64 by decide)) ?_
    have mid : ∀ b, Mid B x S (fun b => (V0 b).m) V0 (V5 b) b 0 n (h b) u (buf0 b) := fun b =>
      toMid b (V5 b) 0 n u (h b) (buf0 b) (by rw [hV5]; exact V4sp b) (by rw [hV5]; exact V4v b)
        (fun j hj _ _ => V5r b j (fun e => by rw [e] at hj; exact absurd hj (by decide)))
        (by rw [hV5, hV4]; rfl) (by rw [hV5, hV4]; rfl)
        (by rw [V5r b _ (by decide)]; exact x21 b) (by rw [V5m]; exact out3 b)
        (by rw [V5m]; exact saved b)
    refine phaseA hR B x S n r (fun b => (V0 b).m) hC V0 hra ret h30 hSS 0 n u (by omega)
      (fun _ => hu0) h hh buf0 V5 mid (fun W hW => ?_)
    refine cont W (fun b => ⟨(hW b).1, ?_⟩)
    have o := (hW b).2
    have un : u + n = n := by omega
    have s0 : stream (V0 b).m B x u n = ChachaPolyCt.readBytes (V0 b).m x n := by
      unfold stream
      rw [hu0]; rfl
    refine upd_of_out o (iter_HB (hC b).bm.rb (hh b) _ _ _) ?_ (fun j hj => ?_) ?_
    · rw [un]; split <;> omega
    · rw [un]
      by_cases hz : n % 16 = 0
      · rw [if_pos hz] at hj; omega
      rw [if_neg hz] at hj ⊢
      have := str1 b (n / 16 * 16 + j) (by omega)
      rw [hu0, Nat.zero_add, ← hu0] at this
      rw [this]
      show (V0 b).m.read8 (at_ x (0 + 16 * (n / 16) + j)) = _
      rw [show 0 + 16 * (n / 16) + j = n / 16 * 16 + j from by omega]
    · rw [un, s0, show at_ x 0 = x from BitVec.add_zero _, iter_acc]
      have : (ChachaPolyCt.readBytes (V0 b).m x n).take (n / 16 * 16)
          = ChachaPolyCt.readBytes (V0 b).m x (16 * (n / 16)) := by
        rw [show n = 16 * (n / 16) + n % 16 from (Nat.div_add_mod n 16).symm]
        rw [bytes_add, show (16 * (n / 16) + n % 16) / 16 = n / 16 from by omega,
          List.take_left' (by rw [bytes_length]; omega)]
      rw [this]
  -- some bytes are buffered
  have nz10 : ∀ b, ((V5 b).r 10#5 == 0#64) = false := fun b => by
    rw [show (V5 b).r 10#5 = BitVec.ofNat 64 u from by rw [hV5]; rfl, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact hu0 this
  refine kpure_q809l hR V5 0x10062c8#64 0x10062cc#64 0x52c8 (.cbz .W64 false (.gpr 10#5) 0x70#64)
    (by decide +kernel) (fun b => by rw [V5m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      have e : (mk (E b) (V5 b) 0x10062c8#64).readReg .W64 (.gpr 10#5) = (V5 b).r 10#5 :=
        r64_q809l _ _ _ _ (by decide)
      simp only [execInstPure, e, nz10 b, Bool.false_eq_true, if_false]
      rfl) ?_
  obtain ⟨c, hc⟩ : ∃ c, c = min (16 - u) n := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by omega
  have cu : u + c ≤ 16 := by omega
  have cn : c ≤ n := by omega
  have cd5 : ∀ b, Code (V5 b).m := fun b => by rw [V5m]; exact cd3 b
  obtain ⟨V6, hV6⟩ : ∃ V6 : Bool → Vw, V6 = fun b => setR (V5 b) 9#5 16#64 := ⟨_, rfl⟩
  refine kpure_q809l hR V6 0x10062cc#64 0x10062d0#64 0x52cc (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0010#16 0)
    (by decide +kernel) cd5 (hra _ (by decide))
    (fun b => by
      rw [hV6]
      simp only [execInstPure, execMoveWide]
      exact w32 (E b) (V5 b) 0x10062cc#64 0x10062d0#64 9#5 _ (by decide) (by decide)) ?_
  have x8v : (16#64 : BitVec 64) - BitVec.ofNat 64 u = BitVec.ofNat 64 (16 - u) := by
    apply BitVec.eq_of_toNat_eq
    have a : (16#64 : BitVec 64).toNat = 16 := rfl
    rw [BitVec.toNat_sub, a]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨V7, hV7⟩ : ∃ V7 : Bool → Vw, V7 = fun b => setR (V6 b) 8#5 (BitVec.ofNat 64 (16 - u)) :=
    ⟨_, rfl⟩
  have V6m : ∀ b, (V6 b).m = M3 b := fun b => by rw [hV6]; exact V5m b
  refine kpure_q809l hR V7 0x10062d0#64 0x10062d4#64 0x52d0
    (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 9#5) (.gpr 10#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [V6m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      have s : shiftVal .W64 ((V6 b).r 10#5) .LSL 0 = (V6 b).r 10#5 := by
        show (V6 b).r 10#5 <<< (0 % 64) = _
        exact BitVec.shiftLeft_zero _
      simp only [execInstPure, execAddSubShift, r64_q809l (E b) (V6 b) _ 9#5 (by decide),
        r64_q809l (E b) (V6 b) _ 10#5 (by decide), s, evalAddSub, Bool.false_eq_true, if_false, if_true,
        subc64]
      rw [show (V6 b).r 9#5 = 16#64 from by rw [hV6]; rfl,
        show (V6 b).r 10#5 = BitVec.ofNat 64 u from by rw [hV6, hV5]; rfl, x8v, hV7]
      exact w64 (E b) (V6 b) 0x10062d0#64 0x10062d4#64 8#5 _ (by decide) (by decide)) ?_
  have V7m : ∀ b, (V7 b).m = M3 b := fun b => by rw [hV7]; exact V6m b
  have V7r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → (V7 b).r j = (V5 b).r j := fun b j h8 h9 => by
    rw [hV7, hV6]; simp only [setR_r, set, if_neg h8, if_neg h9]
  have V719 : ∀ b, (V7 b).r 19#5 = BitVec.ofNat 64 n := fun b => by
    rw [V7r b _ (by decide) (by decide), hV5, hV4]; rfl
  obtain ⟨V8, hV8⟩ : ∃ V8 : Bool → Vw, V8 = fun b =>
      setPs (V7 b) (cmpf (BitVec.ofNat 64 (16 - u)) (BitVec.ofNat 64 n)) := ⟨_, rfl⟩
  refine kpure_q809l hR V8 0x10062d4#64 0x10062d8#64 0x52d4
    (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 19#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [V7m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      rw [ex_cmpr _ _ _ _ _ (by decide) (by decide), hV8, V719,
        show (V7 b).r 8#5 = BitVec.ofNat 64 (16 - u) from by rw [hV7]; rfl]
      rfl) ?_
  obtain ⟨V9, hV9⟩ : ∃ V9 : Bool → Vw, V9 = fun b => setR (V8 b) 8#5 (BitVec.ofNat 64 c) :=
    ⟨_, rfl⟩
  have V8m : ∀ b, (V8 b).m = M3 b := fun b => by rw [hV8]; exact V7m b
  have cc : ∀ b, ConditionHolds .CC (V8 b).ps = decide (16 - u < n) := fun b => by
    rw [hV8]
    show (!(cmpf _ _).c) = _
    rw [cmpf_c_q809l, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nlt,
      Nat.mod_eq_of_lt (show 16 - u < 2 ^ 64 by omega), ← decide_not, decide_eq_decide]
    omega
  refine kpure_q809l hR V9 0x10062d8#64 0x10062dc#64 0x52d8
    (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 19#5) .CC) (by decide +kernel)
    (fun b => by rw [V8m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      rw [ex_csel _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (cc b), hV9,
        show (V8 b).r 8#5 = BitVec.ofNat 64 (16 - u) from by rw [hV8, hV7]; rfl,
        show (V8 b).r 19#5 = BitVec.ofNat 64 n from by rw [hV8]; exact V719 b,
        show (if decide (16 - u < n) = true then BitVec.ofNat 64 (16 - u) else BitVec.ofNat 64 n)
          = BitVec.ofNat 64 c from by
            by_cases hh : 16 - u < n
            · rw [if_pos (by simpa using hh), hc, Nat.min_eq_left (by omega)]
            · rw [if_neg (by simpa using hh), hc, Nat.min_eq_right (by omega)]]
      rfl) ?_
  have V9m : ∀ b, (V9 b).m = M3 b := fun b => by rw [hV9]; exact V8m b
  have V9r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → (V9 b).r j = (V5 b).r j := fun b j h8 h9 => by
    rw [hV9, hV8]; simp only [setR_r, setPs_r, set, if_neg h8]; exact V7r b j h8 h9
  obtain ⟨V10, hV10⟩ : ∃ V10 : Bool → Vw, V10 = fun b =>
      setPs (V9 b) (cmpf (BitVec.ofNat 64 u) 16#64) := ⟨_, rfl⟩
  refine kpure_q809l hR V10 0x10062dc#64 0x10062e0#64 0x52dc
    (.addSubImm .W64 .SUBS .xzr (.gpr 10#5) 0x010#12 false) (by decide +kernel)
    (fun b => by rw [V9m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      rw [ex_cmpi_q809l _ _ _ _ _ (by decide), hV10,
        show (V9 b).r 10#5 = BitVec.ofNat 64 u from by
          rw [V9r b _ (by decide) (by decide), hV5]; rfl]
      rfl) ?_
  have V10m : ∀ b, (V10 b).m = M3 b := fun b => by rw [hV10]; exact V9m b
  have eq16 : ∀ b, ConditionHolds .EQ (V10 b).ps = false := fun b => by
    rw [hV10]
    show (cmpf _ _).z = _
    rw [cmpf_z, decide_eq_false_iff_not]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  refine kpure_q809l hR V10 0x10062e0#64 0x10062e4#64 0x52e0 (.bCond .EQ 0x2c#64) (by decide +kernel)
    (fun b => by rw [V10m]; exact cd3 b) (hra _ (by decide))
    (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (eq16 b) (by decide)) ?_
  have V10r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → (V10 b).r j = (V5 b).r j := fun b j h8 h9 => by
    rw [hV10]; exact V9r b j h8 h9
  obtain ⟨V11, hV11⟩ : ∃ V11 : Bool → Vw, V11 = fun b =>
      setR (setR (setR (V10 b) 9#5 (at_ B 56)) 10#5 (at_ x 0)) 11#5 (BitVec.ofNat 64 c) := ⟨_, rfl⟩
  refine kpure_q809l hR (fun b => setR (V10 b) 9#5 (at_ B 56)) 0x10062e4#64 0x10062e8#64 0x52e4
    (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 21#5) 0x038#12 false) (by decide +kernel)
    (fun b => by rw [V10m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      have h := ex_addi64 (E b) (V10 b) 0x10062e4#64 0x10062e8#64 9#5 21#5 rfl rfl (by decide)
        0x038#12
      rw [h, V10r b _ (by decide) (by decide), V5r b _ (by decide), x21]
      rfl) ?_
  refine kpure_q809l hR (fun b => setR (setR (V10 b) 9#5 (at_ B 56)) 10#5 (at_ x 0)) 0x10062e8#64
    0x10062ec#64 0x52e8 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 20#5) .LSL 0)
    (by decide +kernel) (fun b => by rw [setR_m, V10m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide)]
      simp (config := { decide := true }) only [setR_r, set, if_false]
      rw [V10r b _ (by decide) (by decide), show (V5 b).r 20#5 = at_ x 0 from by rw [hV5, hV4]; rfl]
      rfl) ?_
  refine kpure_q809l hR V11 0x10062ec#64 0x10062f0#64 0x52ec
    (.logicalShift .W64 .ORR (.gpr 11#5) .xzr (.gpr 8#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [setR_m, setR_m, V10m]; exact cd3 b) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV11]
      simp (config := { decide := true }) only [setR_r, set, if_false]
      rw [show (V10 b).r 8#5 = BitVec.ofNat 64 c from by rw [hV10, hV9]; rfl]
      rfl) ?_
  have V11m : ∀ b, (V11 b).m = M3 b := fun b => by rw [hV11]; exact V10m b
  have V11r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 →
      (V11 b).r j = (V5 b).r j := fun b j h8 h9 h10 h11 => by
    rw [hV11]; simp only [setR_r, set, if_neg h9, if_neg h10, if_neg h11]; exact V10r b j h8 h9
  have cp : ∀ b, CopyPre (M3 b) B x u c := fun b => by
    refine ⟨bb, cu, rw4 b 0 96 (by omega), fun j hj => ((hC b).xbyte (w3 b) j (by omega)).2,
      fun j hj => (hC b).xB j (by omega)⟩
  refine copy1 hR B x u c c1 M3 cp cd3 low3 hra V11 (fun W hW => ?_) (c - 1) 0 V11 (by omega)
    (fun b => ?_) (fun b => ?_)
  case refine_2 =>
    refine ⟨?_, by rw [hV11]; rfl, by rw [hV11]; rfl, by rw [hV11, Nat.sub_zero]; rfl⟩
    rw [V11r b _ (by decide) (by decide) (by decide) (by decide), V5r b _ (by decide)]
    exact x21 b
  case refine_3 =>
    rw [V11m]
    exact ⟨Copied.zero _ _ _ _, ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, V11m b⟩⟩
  -- after the first copy
  have X : ∀ b, Copied (M3 b) (W b).m B x u c ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 →
        (W b).r j = (V11 b).r j) ∧ (W b).sp = (V11 b).sp ∧ (W b).v = (V11 b).v := fun b => by
    obtain ⟨m, hcp, ht⟩ := hW b
    exact ⟨ht.m ▸ hcp, ht.keep, ht.sp, ht.v⟩
  have wC : ∀ b, Wrote (InRange (at_ B (56 + u)) c) (M3 b) (W b).m := fun b => (X b).1.wr
  have wW : ∀ b, Wrote (FU B S) (V0 b).m (W b).m := fun b =>
    (w3 b).trans_q809l ((hC b).wsub (wC b) (by omega) (by omega))
  have cdW : ∀ b, Code (W b).m := fun b => (hC b).code (wW b)
  have W19 : ∀ b, (W b).r 19#5 = BitVec.ofNat 64 n := fun b => by
    rw [(X b).2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      V11r b _ (by decide) (by decide) (by decide) (by decide), hV5, hV4]; rfl
  have W20 : ∀ b, (W b).r 20#5 = at_ x 0 := fun b => by
    rw [(X b).2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      V11r b _ (by decide) (by decide) (by decide) (by decide), hV5, hV4]; rfl
  have W21 : ∀ b, (W b).r 21#5 = B := fun b => by
    rw [(X b).2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      V11r b _ (by decide) (by decide) (by decide) (by decide), V5r b _ (by decide), x21]
  have W8 : ∀ b, (W b).r 8#5 = BitVec.ofNat 64 c := fun b => by
    rw [(X b).2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hV11, hV10, hV9]
    rfl
  have W72 : ∀ b, (W b).m.read64 (at_ B 72) = BitVec.ofNat 64 u := fun b => by
    rw [← low3 b]
    refine read64_congr_q809l (P := fun a => ¬ InRange (at_ B (56 + u)) c a)
      (fun a ha => (wC b).rd a ha) _ (fun i hi ha => ?_)
    unfold InRange at ha
    rw [at_add_q809l, toNat_at B _ (by omega), toNat_at B _ (by omega)] at ha
    omega
  obtain ⟨W1, hW1⟩ : ∃ W1 : Bool → Vw, W1 = fun b => setR (W b) 9#5 (BitVec.ofNat 64 u) := ⟨_, rfl⟩
  refine kldrX hR 0x1006308#64 0x100630c#64 0x5308 9#5 21#5 0x48#64 (at_ B 72)
    (fun _ => BitVec.ofNat 64 u) (by decide +kernel) cdW (hra _ (by decide)) rfl rfl
    (fun b => by rw [W21]; rfl)
    (fun b => canRead_rw_q809l ((hC b).rwB (wW b) 72 8 (by omega))) W72 ?_
  rw [show (fun b => mk (E b) (setR (W b) 9#5 (BitVec.ofNat 64 u)) 0x100630c#64)
      = (fun b => mk (E b) (W1 b) 0x100630c#64) from by funext b; rw [hW1]]
  have W1m : ∀ b, (W1 b).m = (W b).m := fun b => by rw [hW1]; rfl
  have cdW1 : ∀ b, Code (W1 b).m := fun b => by rw [W1m]; exact cdW b
  obtain ⟨W2, hW2⟩ : ∃ W2 : Bool → Vw, W2 = fun b => setR (W1 b) 9#5 (BitVec.ofNat 64 (u + c)) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR W2 0x100630c#64 0x1006310#64 0x530c
    (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSL 0) (by decide +kernel) cdW1
    (hra _ (by decide))
    (fun b => by
      have h := ex_add64 (E b) (W1 b) 0x100630c#64 0x1006310#64 9#5 9#5 8#5 rfl rfl rfl (by decide)
      rw [h, hW2, show (W1 b).r 9#5 = BitVec.ofNat 64 u from by rw [hW1]; rfl,
        show (W1 b).r 8#5 = BitVec.ofNat 64 c from by rw [hW1]; exact W8 b, ← BitVec.ofNat_add]) ?_
  have W2m : ∀ b, (W2 b).m = (W b).m := fun b => by rw [hW2]; exact W1m b
  obtain ⟨W3, hW3⟩ : ∃ W3 : Bool → Vw, W3 = fun b => setR (W2 b) 19#5 (BitVec.ofNat 64 (n - c)) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR W3 0x1006310#64 0x1006314#64 0x5310
    (.addSubShift .W64 .SUB (.gpr 19#5) (.gpr 19#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [W2m]; exact cdW b) (hra _ (by decide))
    (fun b => by
      have s : shiftVal .W64 ((W2 b).r 8#5) .LSL 0 = (W2 b).r 8#5 := by
        show (W2 b).r 8#5 <<< (0 % 64) = _
        exact BitVec.shiftLeft_zero _
      have sb : BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n - c) := by
        rw [show n = n - c + c from by omega, BitVec.ofNat_add]
        rw [show n - c + c - c = n - c from by omega]
        exact BitVec.add_sub_cancel _ _
      simp only [execInstPure, execAddSubShift, r64_q809l (E b) (W2 b) _ 19#5 (by decide),
        r64_q809l (E b) (W2 b) _ 8#5 (by decide), s, evalAddSub, Bool.false_eq_true, if_false, if_true,
        subc64]
      rw [show (W2 b).r 19#5 = BitVec.ofNat 64 n from by rw [hW2, hW1]; exact W19 b,
        show (W2 b).r 8#5 = BitVec.ofNat 64 c from by rw [hW2, hW1]; exact W8 b, sb, hW3]
      exact w64 (E b) (W2 b) 0x1006310#64 0x1006314#64 19#5 _ (by decide) (by decide)) ?_
  have W3m : ∀ b, (W3 b).m = (W b).m := fun b => by rw [hW3]; exact W2m b
  obtain ⟨W4, hW4⟩ : ∃ W4 : Bool → Vw, W4 = fun b => setR (W3 b) 20#5 (at_ x c) := ⟨_, rfl⟩
  refine kpure_q809l hR W4 0x1006314#64 0x1006318#64 0x5314
    (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 20#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [W3m]; exact cdW b) (hra _ (by decide))
    (fun b => by
      have h := ex_add64 (E b) (W3 b) 0x1006314#64 0x1006318#64 20#5 20#5 8#5 rfl rfl rfl (by decide)
      rw [h, hW4, show (W3 b).r 20#5 = at_ x 0 from by rw [hW3, hW2, hW1]; exact W20 b,
        show (W3 b).r 8#5 = BitVec.ofNat 64 c from by rw [hW3, hW2, hW1]; exact W8 b, at_add_q809l,
        Nat.zero_add]) ?_
  have W4m : ∀ b, (W4 b).m = (W b).m := fun b => by rw [hW4]; exact W3m b
  obtain ⟨W5, hW5⟩ : ∃ W5 : Bool → Vw, W5 = fun b =>
      setPs (W4 b) (cmpf (BitVec.ofNat 64 (u + c)) 16#64) := ⟨_, rfl⟩
  refine kpure_q809l hR W5 0x1006318#64 0x100631c#64 0x5318
    (.addSubImm .W64 .SUBS .xzr (.gpr 9#5) 0x010#12 false) (by decide +kernel)
    (fun b => by rw [W4m]; exact cdW b) (hra _ (by decide))
    (fun b => by
      rw [ex_cmpi_q809l _ _ _ _ _ (by decide), hW5,
        show (W4 b).r 9#5 = BitVec.ofNat 64 (u + c) from by rw [hW4, hW3, hW2]; rfl]
      rfl) ?_
  have W5m : ∀ b, (W5 b).m = (W b).m := fun b => by rw [hW5]; exact W4m b
  have W5r : ∀ b (j : BitVec 5), 23 ≤ j.toNat → (W5 b).r j = (V4 b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 23 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hW5, hW4, hW3, hW2, hW1]
    simp only [setPs_r, setR_r, set, if_neg (ne 20#5 (by decide)), if_neg (ne 19#5 (by decide)),
      if_neg (ne 9#5 (by decide))]
    rw [(X b).2.1 j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)), V11r b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)), V5r b j (ne _ (by decide))]
  obtain ⟨M4, hM4⟩ : ∃ M : Bool → Memory, M = fun b => (W b).m.write64 (at_ B 72)
      (BitVec.ofNat 64 (u + c)) := ⟨_, rfl⟩
  have rw72 : ∀ b, RwN (W b).m (at_ B 72) 8 := fun b => (hC b).rwB (wW b) 72 8 (by omega)
  have w72 : ∀ (b : Bool) (m : Memory) (v : BitVec 64), RwN m (at_ B 72) 8 →
      Wrote (InRange (at_ B 72) 8) m (m.write64 (at_ B 72) v) := fun b m v h =>
    Wrote.w64_q809l _ (fun i hi => inRange_add _ 8 i (by rw [toNat_at B 72 (by omega)]; omega) hi) h
  have wM4 : ∀ b, Wrote (InRange (at_ B 72) 8) (W b).m (M4 b) := fun b => by
    rw [hM4]; exact w72 b _ _ (rw72 b)
  have w4 : ∀ b, Wrote (FU B S) (V0 b).m (M4 b) := fun b =>
    (wW b).trans_q809l ((hC b).wsub (wM4 b) (by omega) (by omega))
  refine kstr_q809l hR 0x100631c#64 0x1006320#64 0x531c .X64 (.gpr 9#5) 21#5 72#64 (at_ B 72) _
    (Or.inl rfl) (fun _ => BitVec.ofNat 64 (u + c)) M4 (by decide +kernel)
    (fun b => by rw [W5m]; exact cdW b) (hra _ (by decide)) rfl
    (fun b => by rw [show (W5 b).r 21#5 = B from by rw [hW5, hW4, hW3, hW2, hW1]; exact W21 b]; rfl)
    (fun b => by
      exact (r64_q809l (E b) (W5 b) _ 9#5 (by decide)).trans (by rw [hW5, hW4, hW3, hW2]; rfl))
    (fun b => by rw [W5m]; exact rw72 b) (fun b => by rw [hM4, W5m]; rfl) ?_
  have cd4 : ∀ b, Code (M4 b) := fun b => (hC b).code (w4 b)
  have buf4 : ∀ b j, j < u + c → (M4 b).read8 (at_ B (56 + j))
      = (stream (V0 b).m B x u n).getD j 0 := fun b j hj => by
    have e1 : (M4 b).read8 (at_ B (56 + j)) = (W b).m.read8 (at_ B (56 + j)) := by
      refine (wM4 b).rd _ (fun hx => ?_)
      unfold InRange at hx
      rw [toNat_at B 72 (by omega), toNat_at B _ (by omega)] at hx
      omega
    rw [e1]
    by_cases hju : j < u
    · rw [str0 b j hju, ← bufM3 b j (by omega)]
      refine (wC b).rd _ (fun hx => ?_)
      unfold InRange at hx
      rw [toNat_at B (56 + u) (by omega), toNat_at B _ (by omega)] at hx
      omega
    · have a := (X b).1.rd (j - u) (by omega)
      rw [show 56 + u + (j - u) = 56 + j from by omega] at a
      have s1 := str1 b (j - u) (by omega)
      rw [show u + (j - u) = j from by omega] at s1
      rw [a, s1]
      exact ((hC b).xbyte (w3 b) _ (by omega)).1
  have low4 : ∀ b c', 36 ≤ c' → c' + 4 ≤ 56 → (M4 b).read32 (at_ B c')
      = (V0 b).m.read32 (at_ B c') := fun b c' h1 h2 => by
    refine ((wrote_read32 (wM4 b) _ (fun i hi hx => ?_)).trans
      (wrote_read32 (wC b) _ (fun i hi hx => ?_))).trans (low b c' h1 (by omega))
    · unfold InRange at hx
      rw [at_add_q809l, toNat_at B 72 (by omega), toNat_at B _ (by omega)] at hx
      omega
    · unfold InRange at hx
      rw [at_add_q809l, toNat_at B (56 + u) (by omega), toNat_at B _ (by omega)] at hx
      omega
  have sv4 : ∀ b, Saved (M4 b) T (V0 b).r := fun b => by
    refine ((saved b).keep (wC b) (fun i hi => ?_)).keep (wM4 b) (fun i hi => ?_)
    · rw [hT]; exact save_nstruct B x S n r (fun b => (V0 b).m) hC i hi (56 + u) c (by omega)
    · rw [hT]; exact save_nstruct B x S n r (fun b => (V0 b).m) hC i hi 72 8 (by omega)
  have used4 : ∀ b, (M4 b).read64 (at_ B 72) = BitVec.ofNat 64 (u + c) := fun b => by
    rw [hM4]; exact read64_write64_same_q809l _ _ _
  obtain ⟨W6, hW6⟩ : ∃ W6 : Bool → Vw, W6 = fun b => setM (W5 b) (M4 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (W5 b) (M4 b)) 0x1006320#64)
      = (fun b => mk (E b) (W6 b) 0x1006320#64) from by funext b; rw [hW6]]
  have W6m : ∀ b, (W6 b).m = M4 b := fun b => by rw [hW6]; rfl
  have W6sp : ∀ b, (W6 b).sp = T := fun b => by
    rw [hW6, hW5, hW4, hW3, hW2, hW1]
    show (W b).sp = T
    rw [(X b).2.2.1, hV11, hV10, hV9, hV8, hV7, hV6, hV5]; exact V4sp b
  have W6v : ∀ b, (W6 b).v = (V0 b).v := fun b => by
    rw [hW6, hW5, hW4, hW3, hW2, hW1]
    show (W b).v = _
    rw [(X b).2.2.2, hV11, hV10, hV9, hV8, hV7, hV6, hV5]; exact V4v b
  have W619 : ∀ b, (W6 b).r 19#5 = BitVec.ofNat 64 (n - c) := fun b => by
    rw [hW6, hW5, hW4, hW3]; rfl
  have W620 : ∀ b, (W6 b).r 20#5 = at_ x c := fun b => by rw [hW6, hW5, hW4]; rfl
  have W621 : ∀ b, (W6 b).r 21#5 = B := fun b => by
    rw [hW6, hW5, hW4, hW3, hW2, hW1]; exact W21 b
  have W6r : ∀ b (j : BitVec 5), 23 ≤ j.toNat → (W6 b).r j = (V4 b).r j := fun b j hj => by
    rw [hW6]; exact W5r b j hj
  have ne16 : ∀ b, ConditionHolds .NE (W6 b).ps = decide (u + c ≠ 16) := fun b => by
    rw [hW6, hW5]
    show (!(cmpf _ _).z) = _
    rw [cmpf_z, ← decide_not, decide_eq_decide]
    refine not_congr ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  by_cases hfull : u + c ≠ 16
  · -- the input ran out inside the buffer
    refine kpure_q809l hR W6 0x1006320#64 0x1006338#64 0x5320 (.bCond .NE 0x18#64) (by decide +kernel)
      (fun b => by rw [W6m]; exact cd4 b) (hra _ (by decide))
      (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (ne16 b) (by simp [hfull])) ?_
    have cn' : c = n := by omega
    have mid : ∀ b, Mid B x S (fun b => (V0 b).m) V0 (W6 b) b c (n - c) (h b) (u + c)
        (fun j => (stream (V0 b).m B x u n).getD j 0) := fun b =>
      toMid b (W6 b) c (n - c) (u + c) (h b) _ (W6sp b) (W6v b) (fun j hj _ _ => W6r b j hj)
        (W619 b) (W620 b) (W621 b)
        (by
          rw [W6m]
          exact ⟨w4 b, (low4 b 36 (by omega) (by omega)).trans (m36 b),
            (low4 b 40 (by omega) (by omega)).trans (m40 b),
            (low4 b 44 (by omega) (by omega)).trans (m44 b),
            (low4 b 48 (by omega) (by omega)).trans (m48 b),
            (low4 b 52 (by omega) (by omega)).trans (m52 b), used4 b, buf4 b⟩)
        (by rw [W6m]; exact sv4 b)
    refine phaseA hR B x S n r (fun b => (V0 b).m) hC V0 hra ret h30 hSS c (n - c) (u + c) (by omega)
      (fun h => by omega) h hh (fun b j => (stream (V0 b).m B x u n).getD j 0) W6 mid
      (fun Z hZ => ?_)
    refine cont Z (fun b => ⟨(hZ b).1, ?_⟩)
    have o := (hZ b).2
    have l0 : n - c = 0 := by omega
    rw [l0] at o
    simp only [Nat.zero_mod, if_true, Nat.zero_div, iter] at o
    have e0 : (u + n) / 16 * 16 = 0 := by omega
    refine upd_of_out o (hh b) (by omega) (fun j _ => by rw [e0, Nat.zero_add]) ?_
    rw [e0, List.take_zero]; rfl
  -- the buffer is full
  have full : u + c = 16 := by omega
  refine kpure_q809l hR W6 0x1006320#64 0x1006324#64 0x5320 (.bCond .NE 0x18#64) (by decide +kernel)
    (fun b => by rw [W6m]; exact cd4 b) (hra _ (by decide))
    (fun b => ex_bcond_q809l _ _ _ _ _ _ _ (ne16 b) (by simp [full])) ?_
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : Bool → Vw, Y1 = fun b => setR (W6 b) 1#5 (at_ B 56) := ⟨_, rfl⟩
  refine kpure_q809l hR Y1 0x1006324#64 0x1006328#64 0x5324
    (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 0x038#12 false) (by decide +kernel)
    (fun b => by rw [W6m]; exact cd4 b) (hra _ (by decide))
    (fun b => by
      have h := ex_addi64 (E b) (W6 b) 0x1006324#64 0x1006328#64 1#5 21#5 rfl rfl (by decide)
        0x038#12
      rw [h, W621, hY1]; rfl) ?_
  have Y1m : ∀ b, (Y1 b).m = M4 b := fun b => by rw [hY1]; exact W6m b
  refine kpure_q809l hR (fun b => setR (Y1 b) 0#5 B) 0x1006328#64 0x100632c#64 0x5328
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [Y1m]; exact cd4 b) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide),
        show (Y1 b).r 21#5 = B from by rw [hY1]; exact W621 b]
      rfl) ?_
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : Bool → Vw, Y2 = fun b =>
      setR (setR (Y1 b) 0#5 B) 2#5 (BitVec.ofNat 64 (16 * (0 + 1))) := ⟨_, rfl⟩
  refine kpure_q809l hR Y2 0x100632c#64 0x1006330#64 0x532c (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0010#16 0)
    (by decide +kernel) (fun b => by rw [setR_m, Y1m]; exact cd4 b) (hra _ (by decide))
    (fun b => by
      rw [hY2]
      simp only [execInstPure, execMoveWide]
      exact w32 (E b) (setR (Y1 b) 0#5 B) 0x100632c#64 0x1006330#64 2#5 _ (by decide) (by decide)) ?_
  have Y2m : ∀ b, (Y2 b).m = M4 b := fun b => by rw [hY2]; exact Y1m b
  obtain ⟨Y3, hY3⟩ : ∃ Y3 : Bool → Vw, Y3 = fun b => setR (Y2 b) 30#5 0x1006334#64 := ⟨_, rfl⟩
  refine kpure_q809l hR Y3 0x1006330#64 0x1006390#64 0x5330 (.bl 0x60#64) (by decide +kernel)
    (fun b => by rw [Y2m]; exact cd4 b) (hra _ (by decide))
    (fun b => by
      rw [ex_bl, hY3, show (0x1006330#64 + 4#64 : BitVec 64) = 0x1006334#64 by decide]
      exact congrArg (mk (E b) _)
        (show (0x1006330#64 + 0x60#64 : BitVec 64) = 0x1006390#64 by decide)) ?_
  have Y3m : ∀ b, (Y3 b).m = M4 b := fun b => by rw [hY3]; exact Y2m b
  have Y3sp : ∀ b, (Y3 b).sp = S - 48#64 := fun b => by rw [hY3, hY2, hY1, ← hT]; exact W6sp b
  have Y3r : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 30#5 → (Y3 b).r j = (W6 b).r j :=
    fun b j h0 h1 h2 h30' => by
      rw [hY3, hY2, hY1]; simp only [setR_r, set, if_neg h30', if_neg h2, if_neg h1, if_neg h0]
  have UU : (S - 48#64) - 0x30#64 = S - 96#64 := by rw [BitVec.sub_sub]; rfl
  have stkF : ∀ a, Stk (S - 48#64) a → InRange (S - 96#64) 96 a := fun a ha => by
    unfold Stk InRange at ha
    rw [UU] at ha
    unfold InRange
    omega
  have saveStk : ∀ i, i < 48 → ¬ Stk (S - 48#64) (at_ T i) := fun i hi ha => by
    unfold Stk InRange at ha
    have s96 := (hC false).sub
    have e : (at_ T i).toNat = S.toNat - 48 + i := by
      show (T + BitVec.ofNat 64 i).toNat = _
      rw [toNat_add_of_q809l _ _ (by omega), Tn]
    rw [UU, e, s96] at ha
    omega
  have ci : ∀ b, CallIn (Y3 b) B (at_ B 56) 0 (h b) (r b) := fun b => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh b⟩
    · rw [hY3, hY2]; rfl
    · rw [hY3, hY2, hY1]; rfl
    · rw [hY3, hY2]; rfl
    · rw [Y3sp, ← hT]; exact al
    · rw [Y3sp, ← hT, Tn]; omega
    · rw [Y3sp, Y3m, UU]
      exact (w4 b).rwN_q809l (fun j hj => (hC b).stk j (by omega))
    · rw [Y3m]; exact (hC b).blk (w4 b)
    · intro i hi hs
      rw [Y3sp] at hs
      exact (hC b).sB i hi (stkF _ hs)
    · intro i hi hs
      rw [Y3sp, show at_ (at_ B 56) i = at_ B (56 + i) from at_add_q809l B 56 i] at hs
      exact (hC b).sB _ (by omega) (stkF _ hs)
    · rw [Y3m]
      refine ⟨fun j hj => ?_, fun j hj hx => ?_⟩
      · rw [show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j]
        have := (hC b).rwB (w4 b) (56 + j) 1 (by omega) 0 (by omega)
        rw [BitVec.add_zero] at this
        exact ⟨⟨_, this.1, rfl⟩, this.2⟩
      · rw [show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j] at hx
        unfold HS InRange at hx
        rw [toNat_at B 36 (by omega), toNat_at B _ (by omega)] at hx
        omega
    · rw [Y3m]; exact (low4 b 36 (by omega) (by omega)).trans (m36 b)
    · rw [Y3m]; exact (low4 b 40 (by omega) (by omega)).trans (m40 b)
    · rw [Y3m]; exact (low4 b 44 (by omega) (by omega)).trans (m44 b)
    · rw [Y3m]; exact (low4 b 48 (by omega) (by omega)).trans (m48 b)
    · rw [Y3m]; exact (low4 b 52 (by omega) (by omega)).trans (m52 b)
  refine blkCall hR B (at_ B 56) (S - 48#64) 0x1006334#64 r h 0 (by omega) Y3 ci Y3sp
    (fun b => by rw [hY3]; rfl) hra (fun Z hZ => ?_)
  obtain ⟨g, hg⟩ : ∃ g : Bool → L5, g = fun b => iter (r b) (M4 b) (at_ B 56) (h b) 1 := ⟨_, rfl⟩
  have wc : ∀ b, Wrote (fun a => HS B a ∨ Stk (S - 48#64) a) (M4 b) (Z b).m := fun b => by
    have := (hZ b).wr
    rwa [Y3sp, Y3m] at this
  have wZ : ∀ b, Wrote (FU B S) (V0 b).m (Z b).m := fun b => by
    refine (w4 b).trans_q809l ((wc b).mono (fun a ha => ?_))
    rcases ha with ha | ha
    · refine Or.inl ?_
      unfold HS InRange at ha
      unfold InRange
      omega
    · exact Or.inr (stkF a ha)
  have cdZ : ∀ b, Code (Z b).m := fun b => (hC b).code (wZ b)
  have Zr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j ≠ 30#5 → (Z b).r j = (W6 b).r j :=
    fun b j hj h30' => by
      have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
      rw [(hZ b).keep j hj]
      exact Y3r b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) h30'
  have Z21 : ∀ b, (Z b).r 21#5 = B := fun b => by
    rw [Zr b _ (by decide) (by decide)]; exact W621 b
  obtain ⟨M5, hM5⟩ : ∃ M : Bool → Memory, M = fun b => (Z b).m.write64 (at_ B 72) 0#64 := ⟨_, rfl⟩
  have rwZ : ∀ b, RwN (Z b).m (at_ B 72) 8 := fun b => (hC b).rwB (wZ b) 72 8 (by omega)
  have wM5 : ∀ b, Wrote (InRange (at_ B 72) 8) (Z b).m (M5 b) := fun b => by
    rw [hM5]; exact w72 b _ _ (rwZ b)
  have w5 : ∀ b, Wrote (FU B S) (V0 b).m (M5 b) := fun b =>
    (wZ b).trans_q809l ((hC b).wsub (wM5 b) (by omega) (by omega))
  refine kstr_q809l hR 0x1006334#64 0x1006338#64 0x5334 .X64 .xzr 21#5 72#64 (at_ B 72) _
    (Or.inl rfl) (fun _ => 0#64) M5 (by decide +kernel) cdZ (hra _ (by decide)) rfl
    (fun b => by rw [Z21]; rfl) (fun _ => rfl) rwZ (fun b => by rw [hM5]; rfl) ?_
  have keep5 : ∀ b c', 36 ≤ c' → c' + 4 ≤ 56 → (M5 b).read32 (at_ B c') = (Z b).m.read32 (at_ B c') :=
    fun b c' h1 h2 => wrote_read32 (wM5 b) _ (fun i hi hx => by
      unfold InRange at hx
      rw [at_add_q809l, toNat_at B 72 (by omega), toNat_at B _ (by omega)] at hx
      omega)
  have sv5 : ∀ b, Saved (M5 b) T (V0 b).r := fun b => by
    refine ((sv4 b).keep (wc b) (fun i hi ha => ?_)).keep (wM5 b) (fun i hi => ?_)
    · rcases ha with ha | ha
      · rw [hT] at ha
        exact save_nstruct B x S n r (fun b => (V0 b).m) hC i hi 36 20 (by omega) ha
      · exact saveStk i hi ha
    · rw [hT]; exact save_nstruct B x S n r (fun b => (V0 b).m) hC i hi 72 8 (by omega)
  have mid : ∀ b, Mid B x S (fun b => (V0 b).m) V0 (setM (Z b) (M5 b)) b c (n - c) (g b) 0
      (fun _ => 0#8) := fun b => by
    have z := hZ b
    have itg : iter (r b) (Y3 b).m (at_ B 56) (h b) (0 + 1) = g b := by rw [Y3m, hg]
    refine toMid b (setM (Z b) (M5 b)) c (n - c) 0 (g b) _ ?_ ?_ (fun j hj _ h30' => ?_)
      ?_ ?_ ?_ ?_ (sv5 b)
    · show (Z b).sp = T
      rw [z.sp, Y3sp, hT]
    · show (Z b).v = _
      rw [z.v, hY3, hY2, hY1]; exact W6v b
    · rw [setM_r, Zr b j (by omega) h30']
      exact W6r b j hj
    · rw [setM_r, Zr b _ (by decide) (by decide)]; exact W619 b
    · rw [setM_r, Zr b _ (by decide) (by decide)]; exact W620 b
    · exact Z21 b
    · exact ⟨w5 b, (keep5 b 36 (by omega) (by omega)).trans (itg ▸ z.m36),
        (keep5 b 40 (by omega) (by omega)).trans (itg ▸ z.m40),
        (keep5 b 44 (by omega) (by omega)).trans (itg ▸ z.m44),
        (keep5 b 48 (by omega) (by omega)).trans (itg ▸ z.m48),
        (keep5 b 52 (by omega) (by omega)).trans (itg ▸ z.m52),
        by rw [setM_m, hM5]; exact read64_write64_same_q809l _ _ _,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  have hbg : ∀ b, HB (g b) := fun b => by rw [hg]; exact iter_HB (hC b).bm.rb (hh b) _ _ _
  refine phaseA hR B x S n r (fun b => (V0 b).m) hC V0 hra ret h30 hSS c (n - c) 0 (by omega)
    (fun _ => rfl) g hbg (fun _ _ => 0#8) (fun b => setM (Z b) (M5 b)) mid (fun F hF => ?_)
  refine cont F (fun b => ⟨(hF b).1, ?_⟩)
  have o := (hF b).2
  have un : u + n = 16 + (n - c) := by omega
  have um : (u + n) % 16 = (n - c) % 16 := by omega
  have ud : (u + n) / 16 * 16 = 16 + 16 * ((n - c) / 16) := by omega
  -- the first block of the stream is the full buffer
  have blk : ChachaPolyCt.readBytes (M4 b) (at_ B 56) 16 = (stream (V0 b).m B x u n).take 16 := by
    apply List.ext_getElem
    · rw [bytes_length, List.length_take, stream_len]; omega
    · intro j h1 h2
      rw [bytes_length] at h1
      have e : (ChachaPolyCt.readBytes (M4 b) (at_ B 56) 16)[j]'(by rw [bytes_length]; exact h1)
          = (M4 b).read8 (at_ (at_ B 56) j) := by simp [ChachaPolyCt.readBytes, at_]
      rw [e, show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j, buf4 b j (by omega),
        List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [stream_len]; omega)]
      rfl
  have rest : (stream (V0 b).m B x u n).drop 16
      = ChachaPolyCt.readBytes (V0 b).m (at_ x c) (n - c) := by
    unfold stream
    rw [show n = c + (n - c) from by omega, bytes_add, ← List.append_assoc,
      List.drop_left' (by rw [List.length_append, bytes_length, bytes_length]; omega),
      show c + (n - c) - c = n - c from by omega]
  have tk : (stream (V0 b).m B x u n).take (16 + 16 * ((n - c) / 16))
      = ChachaPolyCt.readBytes (M4 b) (at_ B 56) 16
        ++ ChachaPolyCt.readBytes (V0 b).m (at_ x c) (16 * ((n - c) / 16)) := by
    rw [List.take_add, ← blk, rest]
    congr 1
    rw [show n - c = 16 * ((n - c) / 16) + (n - c) % 16 from (Nat.div_add_mod _ 16).symm]
    rw [bytes_add, show (16 * ((n - c) / 16) + (n - c) % 16) / 16 = (n - c) / 16 from by omega,
      List.take_left' (by rw [bytes_length])]
  refine upd_of_out o (iter_HB (hC b).bm.rb (hbg b) _ _ _) ?_ (fun j hj => ?_) ?_
  · rw [um]; split <;> omega
  · by_cases hz : (n - c) % 16 = 0
    · rw [if_pos hz] at hj; omega
    rw [if_neg hz] at hj ⊢
    have s1 := str1 b (c + 16 * ((n - c) / 16) + j) (by omega)
    rw [show (u + n) / 16 * 16 + j = u + (c + 16 * ((n - c) / 16) + j) from by omega, s1]
  · rw [ud, tk, iter_acc, accumulate_append (lv (r b)) 1 _ _ _ (bytes_length _ _ _)]
    refine accumulate_mod _ _ _ _ ?_
    rw [hg]
    show lv (iter (r b) (M4 b) (at_ B 56) (h b) 1) % p1305 = _
    rw [iter_acc]

end

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpdC
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: the contract of `CRYPTO_poly1305_update` for `Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem read64_toNat32 (m : Memory) (a : BitVec 64) :
    (m.read64 a).toNat = (m.read32 a).toNat + 2 ^ 32 * (m.read32 (a + 4#64)).toNat := by
  have e1 : a + 4#64 + 0#64 = a + 4#64 := BitVec.add_zero _
  have e2 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  unfold Mem.read64 Mem.read32
  simp only [e1, e2, e3, e4, toNat_append']
  omega

theorem at_q (q : BitVec 64) (o j : Nat) : q + BitVec.ofNat 64 (o + j) = at_ (at_ q o) j := by
  unfold at_
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem rep_iff (m : Memory) (q : BitVec 64) (key msg : List (BitVec 8)) :
    Rep q (ChachaPolyCt.readBytes m q 512) key msg ↔ MemRep m q key msg := by
  have olt := off_lt q
  have u32 : ∀ j, j + 4 ≤ 100 →
      u32At ((ChachaPolyCt.readBytes m q 512).drop (off q)) j
        = (m.read32 (at_ (at_ q (off q)) j)).toNat := fun j hj => by
    rw [u32_rb _ _ _ _ (by omega), at_q]
  have u32t : ∀ j, j + 4 ≤ 56 →
      u32At (((ChachaPolyCt.readBytes m q 512).drop (off q)).take 56) j
        = (m.read32 (at_ (at_ q (off q)) j)).toNat := fun j hj => by
    rw [u32_take _ _ _ hj, u32 j (by omega)]
  have sl : ∀ o l, o + l ≤ 100 →
      (((ChachaPolyCt.readBytes m q 512).drop (off q)).drop o).take l
        = ChachaPolyCt.readBytes m (at_ (at_ q (off q)) o) l := fun o l h => by
    rw [List.drop_drop, slice_rb _ _ _ _ _ (by omega), at_q]
  have len56 : (((ChachaPolyCt.readBytes m q 512).drop (off q)).take 56).length = 56 := by
    rw [List.length_take, List.length_drop, len_rb]; omega
  have rl : ∀ i, i ≤ 4 → rLimb ((ChachaPolyCt.readBytes m q 512).drop (off q)) i
      = (m.read32 (at_ (at_ q (off q)) (4 * i))).toNat := fun i hi => u32 _ (by omega)
  have hl : ∀ i, i ≤ 4 → hLimb ((ChachaPolyCt.readBytes m q 512).drop (off q)) i
      = (m.read32 (at_ (at_ q (off q)) (36 + 4 * i))).toNat := fun i hi => u32 _ (by omega)
  have lvr : limbVal (rLimb ((ChachaPolyCt.readBytes m q 512).drop (off q)))
      = lv (rOf m (at_ q (off q))) := by
    unfold limbVal
    rw [rl 0 (by omega), rl 1 (by omega), rl 2 (by omega), rl 3 (by omega), rl 4 (by omega)]
    rfl
  have lvh : limbVal (hLimb ((ChachaPolyCt.readBytes m q 512).drop (off q)))
      = lv (hOf m (at_ q (off q))) := by
    unfold limbVal
    rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega), hl 4 (by omega)]
    rfl
  have used : leBytesToNum ((((ChachaPolyCt.readBytes m q 512).drop (off q)).drop 72).take 8)
      = (m.read64 (at_ (at_ q (off q)) 72)).toNat := by
    rw [sl 72 8 (by omega), le_rb8, read64_toNat32]
  have rt : ∀ i, i ≤ 4 → rLimb (((ChachaPolyCt.readBytes m q 512).drop (off q)).take 56) i
      = (m.read32 (at_ (at_ q (off q)) (4 * i))).toNat := fun i hi => u32t _ (by omega)
  have st : ∀ i, i ≤ 4 → sLimb (((ChachaPolyCt.readBytes m q 512).drop (off q)).take 56) i
      = (m.read32 (at_ (at_ q (off q)) (16 + 4 * i))).toNat := fun i hi => u32t _ (by omega)
  have ht : ∀ i, i ≤ 4 → hLimb (((ChachaPolyCt.readBytes m q 512).drop (off q)).take 56) i
      = (m.read32 (at_ (at_ q (off q)) (36 + 4 * i))).toNat := fun i hi => u32t _ (by omega)
  unfold Rep
  simp only [len_rb, true_and]
  rw [lvr, lvh, used]
  have k : msg.length % 16 ≤ 16 := by omega
  rw [sl 56 (msg.length % 16) (by omega), sl 80 16 (by omega)]
  constructor
  · rintro ⟨kl, ok, hr, hu, hbf, htl, hac⟩
    obtain ⟨-, r0, r1, r2, r3, r4, hs, h0, hh⟩ := ok
    rw [rt 0 (by omega)] at r0
    rw [rt 1 (by omega)] at r1
    rw [rt 2 (by omega)] at r2
    rw [rt 3 (by omega)] at r3
    rw [rt 4 (by omega)] at r4
    rw [ht 0 (by omega)] at h0
    have s : ∀ i, 1 ≤ i → i ≤ 4 → (m.read32 (at_ (at_ q (off q)) (16 + 4 * i))).toNat
        = 5 * (m.read32 (at_ (at_ q (off q)) (4 * i))).toNat := fun i a b => by
      rw [← st i b, ← rt i b]; exact hs i a b
    have h' : ∀ i, 1 ≤ i → i ≤ 4 → (m.read32 (at_ (at_ q (off q)) (36 + 4 * i))).toNat < 2 ^ 26 :=
      fun i a b => by rw [← ht i b]; exact hh i a b
    exact ⟨kl, ⟨r0, r1, r2, r3, r4⟩, s 1 (by omega) (by omega), s 2 (by omega) (by omega),
      s 3 (by omega) (by omega), s 4 (by omega) (by omega),
      ⟨h0, h' 1 (by omega) (by omega), h' 2 (by omega) (by omega), h' 3 (by omega) (by omega),
        h' 4 (by omega) (by omega)⟩, hr, hu, hbf, htl, hac⟩
  · intro x
    refine ⟨x.klen, ⟨len56, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, x.rv, x.used, x.buf, x.tail, x.acc⟩
    · rw [rt 0 (by omega)]; exact x.br.b0
    · rw [rt 1 (by omega)]; exact x.br.b1
    · rw [rt 2 (by omega)]; exact x.br.b2
    · rw [rt 3 (by omega)]; exact x.br.b3
    · rw [rt 4 (by omega)]; exact x.br.b4
    · intro i a b
      rw [st i b, rt i b]
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
      exacts [x.s1, x.s2, x.s3, x.s4]
    · rw [ht 0 (by omega)]; exact x.hb.b0
    · intro i a b
      rw [ht i b]
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
      exacts [x.hb.b1, x.hb.b2, x.hb.b3, x.hb.b4]

theorem ofNat_toNat32 (v : BitVec 32) : v = BitVec.ofNat 32 v.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The facts about a state that represents something. -/
theorem blkMem_of {m : Memory} {q : BitVec 64} {key msg : List (BitVec 8)}
    (x : MemRep m q key msg) (hb : (at_ q (off q)).toNat + 96 < 2 ^ 64)
    (hrw : RwN m (at_ (at_ q (off q)) 0) 56) (hc : Code m) :
    BlkMem m (at_ q (off q)) (rOf m (at_ q (off q))) := by
  have w : ∀ (c n : Nat), (m.read32 (at_ (at_ q (off q)) c)).toNat = n →
      m.read32 (at_ (at_ q (off q)) c) = BitVec.ofNat 32 n := fun c n e => by
    rw [← e]; exact ofNat_toNat32 _
  exact ⟨hb, hrw, hc, x.br, w _ _ rfl, w _ _ rfl, w _ _ rfl, w _ _ rfl, w _ _ rfl, w _ _ x.s1,
    w _ _ x.s2, w _ _ x.s3, w _ _ x.s4⟩

/-- `Upd` takes a state representing `msg` to one representing `msg` followed by the input. -/
theorem memRep_upd {m0 m' : Memory} {q x S : BitVec 64} {n u : Nat} {key msg : List (BitVec 8)}
    (R : MemRep m0 q key msg) (hu : u = msg.length % 16)
    (hC : Ctx m0 (at_ q (off q)) x S n (rOf m0 (at_ q (off q))))
    (U : Upd (at_ q (off q)) x S n u (rOf m0 (at_ q (off q))) (hOf m0 (at_ q (off q))) m0 m') :
    MemRep m' q key (msg ++ ChachaPolyCt.readBytes m0 x n) := by
  obtain ⟨h', hb', wr, a36, a40, a44, a48, a52, used, buf, acc⟩ := U
  have bb := hC.bm.bnd
  have low : ∀ c, c + 4 ≤ 36 → m'.read32 (at_ (at_ q (off q)) c)
      = m0.read32 (at_ (at_ q (off q)) c) := fun c hc => hC.low wr c (Or.inl hc)
  have er : rOf m' (at_ q (off q)) = rOf m0 (at_ q (off q)) := by
    unfold rOf
    rw [low 0 (by omega), low 4 (by omega), low 8 (by omega), low 12 (by omega), low 16 (by omega)]
  have eh : hOf m' (at_ q (off q)) = h' := by
    have t : ∀ n : Nat, n < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 → (BitVec.ofNat 32 n).toNat = n := fun n h => by
      rw [BitVec.toNat_ofNat]; omega
    have t' : ∀ n : Nat, n < 2 ^ 26 → (BitVec.ofNat 32 n).toNat = n := fun n h => t n (by omega)
    unfold hOf
    rw [a36, a40, a44, a48, a52, t _ hb'.b0, t' _ hb'.b1, t' _ hb'.b2, t' _ hb'.b3, t' _ hb'.b4]
  have ml : (msg ++ ChachaPolyCt.readBytes m0 x n).length = msg.length + n := by
    rw [List.length_append, bytes_length]
  have m16 : (msg.length + n) % 16 = (u + n) % 16 := by omega
  have kk : (msg.length + n) / 16 * 16 = msg.length / 16 * 16 + (u + n) / 16 * 16 := by omega
  have bufm : ChachaPolyCt.readBytes m0 (at_ (at_ q (off q)) 56) u
      = msg.drop (msg.length / 16 * 16) := by rw [hu]; exact R.buf
  have kl : (msg.take (msg.length / 16 * 16)).length = msg.length / 16 * 16 := by
    rw [List.length_take]; omega
  have split : msg ++ ChachaPolyCt.readBytes m0 x n
      = msg.take (msg.length / 16 * 16) ++ stream m0 (at_ q (off q)) x u n := by
    unfold stream
    rw [bufm, ← List.append_assoc, List.take_append_drop]
  refine ⟨R.klen, er ▸ R.br, ?_, ?_, ?_, ?_, eh ▸ hb', er ▸ R.rv, ?_, ?_, ?_, ?_⟩
  · rw [er, low 20 (by omega)]; exact R.s1
  · rw [er, low 24 (by omega)]; exact R.s2
  · rw [er, low 28 (by omega)]; exact R.s3
  · rw [er, low 32 (by omega)]; exact R.s4
  · rw [used, ml, m16, BitVec.toNat_ofNat]; omega
  · rw [ml, m16, buf, kk]
    conv => rhs; rw [split]
    rw [← List.drop_drop, List.drop_left' kl]
  · rw [← R.tail]
    refine rbytes_ext (fun j hj => ?_)
    rw [show at_ (at_ (at_ q (off q)) 80) j = at_ (at_ q (off q)) (80 + j) from at_add_q809l _ 80 j]
    exact wr.rd _ (hC.nF _ (Or.inr (by omega)))
  · rw [eh, ml, kk]
    conv => rhs; rw [split]
    have t : (msg.take (msg.length / 16 * 16) ++ stream m0 (at_ q (off q)) x u n).take
          (msg.length / 16 * 16 + (u + n) / 16 * 16)
        = msg.take (msg.length / 16 * 16)
          ++ (stream m0 (at_ q (off q)) x u n).take ((u + n) / 16 * 16) := by
      have h := List.take_length_add_append (l₁ := msg.take (msg.length / 16 * 16))
        (l₂ := stream m0 (at_ q (off q)) x u n) ((u + n) / 16 * 16)
      rwa [kl] at h
    rw [t, accumulate_append _ (msg.length / 16) _ _ _ (by rw [kl]; omega), acc, R.rv]
    exact accumulate_mod _ _ _ _ R.acc

theorem returnSites_update : returnSites polyUpdateAddr = [0x1003d94#64, 0x1003dc8#64, 0x1003e54#64,
    0x1003ed4#64, 0x1004014#64, 0x1004130#64, 0x10041bc#64, 0x1004254#64, 0x1004268#64,
    0x100427c#64, 0x1004454#64, 0x1004488#64, 0x10044d4#64, 0x1004554#64, 0x1004690#64,
    0x1004740#64, 0x10047dc#64] := by
  decide +kernel

theorem lt_update {ra : BitVec 64} (h : ra ∈ returnSites polyUpdateAddr) : ra.toNat < 0x1006000 := by
  rw [returnSites_update] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

set_option maxHeartbeats 4000000 in
/-- `CRYPTO_poly1305_update` satisfies its contract for `Rep`. -/
theorem update_ct (k : State → State) :
    PlainCall (kernelProgram k) polyUpdateAddr pUpdateShape
      (fun p s => PolyHolds Rep p.arg.q p.arg.mlen s ∧ BufDisjoint (stBuf p.arg.q) (p.arg.x, p.arg.n))
      (fun p s₀ => plainSecOut p.sec p.stackLo (pUpdateShape p) (fun _ => False) s₀)
      (fun p s₀ s => ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes s₀.mem p.arg.q 512) key m →
        Rep p.arg.q (ChachaPolyCt.readBytes s.mem p.arg.q 512) key
          (m ++ ChachaPolyCt.readBytes s₀.mem p.arg.x p.arg.n)) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, hal1, hra1, hpre1, hph1, hdis⟩ := h1
  obtain ⟨hdit2, -, -, hpre2, hph2, -⟩ := h2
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
  have hpc : ∀ b, (E b).pc = 0x100629c#64 :=
    @both (fun s => s.pc = 0x100629c#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have hsp : s2.sp = s1.sp := (hlow.2.2.2.2.2.2.2.1).symm
  have pre : ∀ b, PlainPre p.sec p.stackLo (pUpdateShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (pUpdateShape p) s) hpre1 hpre2
  have hph : ∀ b, PolyHolds Rep p.arg.q p.arg.mlen (E b) :=
    @both (fun s => PolyHolds Rep p.arg.q p.arg.mlen s) hph1 hph2
  have hR : Run E E := ⟨hrun, hdit⟩
  obtain ⟨ra, hrad⟩ : ∃ ra, ra = s1.regs.read 30 := ⟨_, rfl⟩
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = ra :=
    @both (fun s => s.regs.read 30 = ra) hrad.symm (by rw [h30]; exact hrad.symm)
  have ralt : ra.toNat < 0x1006000 := by rw [hrad]; exact lt_update hra1
  have hraNe : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (E b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact ne_ra ralt h
  obtain ⟨q, hq⟩ : ∃ q, q = p.arg.q := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = p.arg.x := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = p.arg.n := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s1.sp := ⟨_, rfl⟩
  have spE : ∀ b, (E b).sp = S := @both (fun s => s.sp = S) hS.symm (by rw [hsp]; exact hS.symm)
  have x0 : ∀ b, (E b).regs.regs 0#5 = q := fun b => by
    rw [hq]; exact (pre b).1.1 0 (by simp [pUpdateShape]) (by omega)
  have x1 : ∀ b, (E b).regs.regs 1#5 = x := fun b => by
    rw [hx]; exact (pre b).1.1 1 (by simp [pUpdateShape]) (by omega)
  have x2 : ∀ b, (E b).regs.regs 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [hn]; exact (pre b).1.1 2 (by simp [pUpdateShape]) (by omega)
  have bq : q.toNat + 512 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    rw [hq]; exact (h (stBuf p.arg.q) (by simp [pUpdateShape, stBuf])).2
  have bx : x.toNat + n ≤ 2 ^ 64 ∧ n < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    have := h (p.arg.x, p.arg.n) (by simp [pUpdateShape])
    rw [hx, hn]; exact ⟨this.2, this.1⟩
  have inr : ∀ (a : BitVec 64) (l j : Nat), a.toNat + l ≤ 2 ^ 64 → j < l →
      InRange a l (a + BitVec.ofNat 64 j) := by
    intro a l j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + l
    have := a.isLt
    rw [toNat_add_of_q809l a j (by omega)]
    omega
  have olt := off_lt q
  obtain ⟨B, hB⟩ : ∃ B, B = at_ q (off q) := ⟨_, rfl⟩
  have Bn : B.toNat = q.toNat + off q := by
    rw [hB]; exact toNat_add_of_q809l q _ (by omega)
  have Bq : ∀ c, c < 96 → InRange q 512 (at_ B c) := fun c hc => by
    rw [hB, ← at_q]; exact inr q 512 _ bq (by omega)
  have rwq : ∀ b y, InRange q 512 y → IsRw (E b).mem y := fun b y hy => by
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
    exact h (stBuf p.arg.q) (by simp [pUpdateShape]) y (by rw [← hq]; exact hy)
  have need : p.stackLo.toNat + 1024 ≤ S.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [spE] at h; exact h
  have Sl := S.isLt
  have sub : (S - 96#64).toNat = S.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have inStk : ∀ b a, InRange (S - 96#64) 96 a → stackBelow p.stackLo (E b).sp a := fun b a ha => by
    unfold InRange at ha
    rw [sub] at ha
    rw [spE]
    unfold stackBelow
    omega
  have al : (S &&& 0b1111#64) = 0#64 := by
    rw [align_iff, hS]; exact hal1
  -- the representation facts
  have mr : ∀ b, ∃ key msg, msg.length = p.arg.mlen ∧ MemRep (E b).mem q key msg := fun b => by
    obtain ⟨key, msg, hl, hr⟩ := hph b
    exact ⟨key, msg, hl, (rep_iff _ _ _ _).mp (hq ▸ hr)⟩
  obtain ⟨u, hu⟩ : ∃ u, u = p.arg.mlen % 16 := ⟨_, rfl⟩
  have used : ∀ b, (E b).mem.read64 (at_ B 72) = BitVec.ofNat 64 u := fun b => by
    obtain ⟨key, msg, hl, R⟩ := mr b
    apply BitVec.eq_of_toNat_eq
    rw [hB, R.used, hl, BitVec.toNat_ofNat, hu]; omega
  have ctx : ∀ b, Ctx (E b).mem B x S n (rOf (E b).mem B) := fun b => by
    obtain ⟨key, msg, hl, R⟩ := mr b
    have rwB : RwN (E b).mem (at_ B 0) 96 := fun j hj => by
      rw [at_add_q809l, Nat.zero_add]; exact rwq b _ (Bq j hj)
    have xin : ∀ j, j < n → InBuf (p.arg.x, p.arg.n) (at_ x j) := fun j hj => by
      show InRange p.arg.x p.arg.n (at_ x j)
      rw [← hx, ← hn]; exact inr x n j bx.1 hj
    have dis : ∀ a, InRange q 512 a → ¬ InBuf (p.arg.x, p.arg.n) a := fun a ha =>
      hdis a (by show InRange p.arg.q 512 a; rw [← hq]; exact ha)
    refine
      { bm := ?_, rw := rwB, stk := ?_, xrd := ?_, xB := ?_, xS := ?_, sB := ?_, al := al,
        lo := by omega, nlt := bx.2 }
    · rw [hB]
      exact blkMem_of R (by rw [← hB, Bn]; omega)
        (by rw [← hB]; exact fun j hj => rwB j (by omega)) (code_of_loaded_q809l (hiE b))
    · intro j hj
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
      refine (h.2 _ (inStk b _ ?_)).1
      exact inRange_add _ 96 j (by omega) hj
    · intro j hj
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := pre b
      exact h (p.arg.x, p.arg.n) (by simp [pUpdateShape]) _ (xin j hj)
    · intro j hj ha
      unfold InRange at ha
      rw [toNat_at B 0 (by omega)] at ha
      refine dis (at_ x j) ?_ (xin j hj)
      unfold InRange
      omega
    · intro j hj ha
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre b
      exact h (p.arg.x, p.arg.n) (by simp [pUpdateShape]) _ (xin j hj) (inStk b _ ha)
    · intro j hj ha
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre b
      refine h (stBuf p.arg.q) (by simp [pUpdateShape]) (at_ B j) ?_ (inStk b _ ha)
      show InRange p.arg.q 512 (at_ B j)
      rw [← hq]; exact Bq j hj
  have hbE : ∀ b, HB (hOf (E b).mem B) := fun b => by
    obtain ⟨key, msg, hl, R⟩ := mr b
    rw [hB]; exact R.hb
  -- run it
  have goalR : Reach k E E (fun T => ∀ b, Ret (Foot (pUpdateShape p) p.stackLo (E b).sp) (E b) (T b)
      ∧ ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
        Rep p.arg.q (ChachaPolyCt.readBytes (T b).mem p.arg.q 512) key
          (m ++ ChachaPolyCt.readBytes (E b).mem p.arg.x p.arg.n)) := by
    have start : E = fun b => mk (E b) (ofState (E b)) 0x100629c#64 := by
      funext b; rw [← hpc b]; exact (mk_ofState _).symm
    have key := updExec (k := k) (s₀ := E) (Q := fun T => ∀ b,
        Ret (Foot (pUpdateShape p) p.stackLo (E b).sp) (E b) (T b)
        ∧ ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
          Rep p.arg.q (ChachaPolyCt.readBytes (T b).mem p.arg.q 512) key
            (m ++ ChachaPolyCt.readBytes (E b).mem p.arg.x p.arg.n))
      (E := E) hR q x S n u (fun b => rOf (E b).mem B) (fun b => hOf (E b).mem B)
      (fun b => ofState (E b)) (fun b => hB ▸ ctx b)
      (fun b => by
        have w : ∀ c, (E b).mem.read32 (at_ (at_ q (off q)) c)
            = BitVec.ofNat 32 ((E b).mem.read32 (at_ B c)).toNat := fun c => by
          rw [← hB]; exact ofNat_toNat32 _
        exact ⟨x0 b, x1 b, x2 b, spE b, by omega, hbE b, w 36, w 40, w 44, w 48, w 52,
          hB ▸ used b⟩)
      hraNe ra hra (fun W hW => ?_)
    · have e : (fun b => mk (E b) (ofState (E b)) 0x100629c#64) = E := start.symm
      rw [e] at key
      exact key
    refine Reach.done_q809l (fun b => Or.inl ⟨hrun b, (hra b).symm, (hW b).1.sp.trans (spE b).symm⟩) (fun b => ?_)
    obtain ⟨F, U⟩ := hW b
    rw [← hB] at U
    have wr : Wrote (FU B S) (E b).mem (W b).m := by
      obtain ⟨_, _, w, _⟩ := U; exact w
    refine ⟨⟨(hra b).symm, fun i hi => F.keep i (by omega), F.sp.trans (spE b).symm,
      fun i _ _ => by show (⟨(W b).v⟩ : VRegFile).read i = _; rw [F.v]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, wr.mono (fun a ha => ?_)⟩, fun key msg hr => ?_⟩
    · rcases ha with ha | ha
      · refine Or.inl ⟨stBuf p.arg.q, by simp [pUpdateShape], ?_⟩
        show InRange p.arg.q 512 a
        rw [← hq]
        unfold InRange at ha ⊢
        rw [toNat_at B 36 (by omega)] at ha
        omega
      · exact Or.inr (inStk b a ha)
    · rw [← hq] at hr ⊢
      rw [← hx, ← hn]
      have R := (rep_iff _ _ _ _).mp hr
      refine (rep_iff _ _ _ _).mpr (memRep_upd (u := u) (S := S) R ?_ (hB ▸ ctx b) (hB ▸ U))
      have h1 := R.used
      rw [← hB, used b, BitVec.toNat_ofNat] at h1
      omega
  exact (by rw [← E1, ← E2]; exact leaf_finish (extra := fun b s =>
    ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
      Rep p.arg.q (ChachaPolyCt.readBytes s.mem p.arg.q 512) key
        (m ++ ChachaPolyCt.readBytes (E b).mem p.arg.x p.arg.n)) hlowE hiE hrun pre goalR)

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyAll
/-!
# q772 Poly1305: `exists_polyOk`
-/

open ChachaPolyCt

namespace Q772

theorem exists_polyOk :
    ∀ k, KernelOk k → ∃ PRep, PolyOk (kernelProgram k) PRep :=
  fun k _ => ⟨Poly.Rep, Poly.init_ct k, Poly.update_ct k, Poly.finish_ct_q809l k⟩

end Q772
end

section
-- module Solutions.Q809L.Q809W.Leaf
open Arm64 ChachaPolyCt

theorem ChachaPolyCt.exists_polyOk_dev :
    ∀ k, KernelOk k → ∃ PRep, PolyOk (kernelProgram k) PRep :=
  @Q772.exists_polyOk
end

theorem solution : type_of% @ChachaPolyCt.exists_polyOk_dev := @ChachaPolyCt.exists_polyOk_dev
