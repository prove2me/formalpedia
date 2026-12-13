-- Prove2me | solution 1 for Q772.Poly.finish_ct_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:50.349453+00:00
-- url     : https://prove2.me/submissions/1c141ece-ec48-4d06-9a67-19ca798a608f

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
import Theorems.hex_73.hex_4a.Thm_Q772_Poly_finTail_q809l
import Theorems.hex_da.hex_3b.Thm_Q772_Poly_inR_inv_q809l
import Theorems.hex_69.hex_74.Thm_Q772_Poly_kblk_q809l
import Theorems.hex_fd.hex_c3.Thm_Q772_Poly_kldpW_q809l
import Theorems.hex_19.hex_5f.Thm_Q772_Poly_kldpX_sp_q809l
import Theorems.hex_3f.hex_ef.Thm_Q772_Poly_kldrW_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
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
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_78.hex_07.Thm_Q772_code_of_loaded_q809l
import Theorems.hex_7f.hex_4f.Thm_Q772_read32_write32_apart_q809l
import Theorems.hex_24.hex_b4.Thm_Q772_read32_write32_same_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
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

namespace Q772

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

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

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans_q809l (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))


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

include hm

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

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

/-! ## Word values -/

theorem toNat_and_m26 (x : BitVec 32) : (x &&& 0x3ffffff#32).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 26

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

theorem ne_ra {ra pc : BitVec 64} (h : ra.toNat < 0x1006000) (hp : 0x1006000 ≤ pc.toNat) : pc ≠ ra := by
  intro e; rw [e] at hp; omega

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

theorem mulL_HB {r a : L5} (hr : RB r) (ha : AB a) : HB (mulL r a) := by
  obtain ⟨-, -, -, -, -, h6⟩ := mul_bounds a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4
    ha.b0 ha.b1 ha.b2 ha.b3 ha.b4 hr.b0 hr.b1 hr.b2 hr.b3 hr.b4
  exact ⟨h6, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide)⟩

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

theorem lv_mulL (r a : L5) : lv (mulL r a) % p1305 = lv r * lv a % p1305 := by
  have := mul_mod a.l0 a.l1 a.l2 a.l3 a.l4 r.l0 r.l1 r.l2 r.l3 r.l4
  exact this.trans (congrArg (· % p1305) (Nat.mul_comm _ _))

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

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMemset
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: `memset(D, 0, L)` for `1 ≤ L ≤ 14`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem at_eq_at {D : BitVec 64} {i j : Nat} (hi : i < 64) (hj : j < 64) :
    at_ D i = at_ D j ↔ i = j := by
  constructor
  · intro h
    unfold at_ at h
    have h' := congrArg (fun z => z - D) h
    simp only [BitVec.add_comm D, BitVec.add_sub_cancel] at h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

theorem zr (sz : MemWidth) (m : Memory) (D : BitVec 64) (o j : Nat) (hj : j < 32) (ho : o ≤ 16) :
    (zeroW sz m (at_ D o)).read8 (at_ D j)
      = if o ≤ j ∧ j < o + sz.bytes then 0#8 else m.read8 (at_ D j) := by
  have e : ∀ i : Nat, i < 8 → (at_ D j = at_ D o + BitVec.ofNat 64 i ↔ j = o + i) := fun i hi => by
    rw [at_add_q809l]; exact at_eq_at (by omega) (by omega)
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  have e4 := e 4 (by omega)
  have e5 := e 5 (by omega)
  have e6 := e 6 (by omega)
  have e7 := e 7 (by omega)
  have z : at_ D o + BitVec.ofNat 64 0 = at_ D o := BitVec.add_zero _
  rw [z] at e0
  cases sz <;> unfold zeroW Mem.writeSized <;> simp only [MemWidth.bytes]
  · rw [read8_write8]
    by_cases h : j = o
    · rw [if_pos (e0.mpr h), if_pos (by omega)]; rfl
    · rw [if_neg (fun c => h (by have := e0.mp c; omega)), if_neg (by omega)]
  · unfold Mem.write16
    simp only [read8_write8]
    have z0 : at_ D o + 0#64 = at_ D o := BitVec.add_zero _
    have o1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    rw [z0, o1]
    simp only [e0, e1]
    by_cases h : o ≤ j ∧ j < o + 2
    · rw [if_pos h]
      rcases (show j = o + 1 ∨ j = o + 0 by omega) with c | c
      · rw [if_pos c]; rfl
      · rw [if_neg (by omega), if_pos c]; rfl
    · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
  · unfold Mem.write32
    simp only [read8_write8]
    have z0 : at_ D o + 0#64 = at_ D o := BitVec.add_zero _
    have o1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have o2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have o3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    rw [z0, o1, o2, o3]
    simp only [e0, e1, e2, e3]
    by_cases h : o ≤ j ∧ j < o + 4
    · rw [if_pos h]
      rcases (show j = o + 3 ∨ j = o + 2 ∨ j = o + 1 ∨ j = o + 0 by omega) with c | c | c | c
      · rw [if_pos c]; rfl
      · rw [if_neg (by omega), if_pos c]; rfl
      · rw [if_neg (by omega), if_neg (by omega), if_pos c]; rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos c]; rfl
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold Mem.write64
    simp only [read8_write8]
    have z0 : at_ D o + 0#64 = at_ D o := BitVec.add_zero _
    have o1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have o2 : (2#64 : BitVec 64) = BitVec.ofNat 64 2 := rfl
    have o3 : (3#64 : BitVec 64) = BitVec.ofNat 64 3 := rfl
    have o4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
    have o5 : (5#64 : BitVec 64) = BitVec.ofNat 64 5 := rfl
    have o6 : (6#64 : BitVec 64) = BitVec.ofNat 64 6 := rfl
    have o7 : (7#64 : BitVec 64) = BitVec.ofNat 64 7 := rfl
    rw [z0, o1, o2, o3, o4, o5, o6, o7]
    simp only [e0, e1, e2, e3, e4, e5, e6, e7]
    have zz : ∀ n : Nat, (0#64 : BitVec 64).extractLsb' n 8 = 0#8 := fun n => by simp
    simp only [zz]
    by_cases h : o ≤ j ∧ j < o + 8
    · rw [if_pos h]
      repeat' split
      all_goals first | rfl | omega
    · rw [if_neg h]
      repeat' split
      all_goals first | rfl | omega

theorem zwr (sz : MemWidth) (m : Memory) (D : BitVec 64) (hD : D.toNat + 16 < 2 ^ 64) (o N : Nat)
    (ho : o + sz.bytes ≤ N) (hN : N ≤ 16) (rw : RwN m D 16) :
    Wrote (InRange D N) m (zeroW sz m (at_ D o)) := by
  have ins : ∀ o n : Nat, o + n ≤ N → InSet (InRange D N) (at_ D o) n := fun o n h i hi => by
    rw [at_add_q809l]; exact inRange_add D N (o + i) (by omega) (by omega)
  have rwa : ∀ o n : Nat, o + n ≤ N → RwN m (at_ D o) n := fun o n h => rwN_sub rw o n (by omega)
  cases sz <;> simp only [MemWidth.bytes] at ho <;> unfold zeroW Mem.writeSized <;>
    simp only []
  · exact Wrote.w8 _ (by
      have := ins o 1 ho 0 (by omega)
      rwa [show at_ D o + BitVec.ofNat 64 0 = at_ D o from BitVec.add_zero _] at this)
      (by
      have := rwa o 1 ho 0 (by omega)
      rwa [show at_ D o + BitVec.ofNat 64 0 = at_ D o from BitVec.add_zero _] at this)
  · unfold Mem.write16
    exact ((Wrote.refl_q809l _ m).next (ins o 2 ho) (rwa o 2 ho) (i := 0) (by omega) _).next
      (ins o 2 ho) (rwa o 2 ho) (i := 1) (by omega) _
  · exact Wrote.w32_q809l _ (ins o 4 ho) (rwa o 4 ho)
  · exact Wrote.w64_q809l _ (ins o 8 ho) (rwa o 8 ho)

/-- Two overlapping zero stores, at `0` and at `L - s`, zero the first `L` bytes. -/
theorem two_zero (sz : MemWidth) (m : Memory) (D : BitVec 64) (hD : D.toNat + 16 < 2 ^ 64) (L : Nat)
    (h1 : sz.bytes ≤ L) (h2 : L ≤ 2 * sz.bytes) (hL : L ≤ 14) (rw : RwN m D 16) :
    Wrote (InRange D L) m (zeroW sz (zeroW sz m (at_ D 0)) (at_ D (L - sz.bytes))) ∧
      ∀ j, j < L → (zeroW sz (zeroW sz m (at_ D 0)) (at_ D (L - sz.bytes))).read8 (at_ D j) = 0#8 := by
  have w1 := zwr sz m D hD 0 L (by omega) (by omega) rw
  refine ⟨w1.trans_q809l (zwr sz _ D hD _ L (by omega) (by omega) (w1.rwN_q809l rw)), fun j hj => ?_⟩
  rw [zr sz _ D _ j (by omega) (by omega), zr sz m D 0 j (by omega) (by omega)]
  by_cases a : L - sz.bytes ≤ j ∧ j < L - sz.bytes + sz.bytes
  · rw [if_pos a]
  · rw [if_neg a, if_pos (by omega)]

theorem ex_dup (E : State) (V : Vw) (pc : BitVec 64) (h : V.r 1#5 = 0#64) :
    execInstPure (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) (mk E V pc)
      = mk E (setVr V 0#5 0#128) (pc + 4#64) := by
  have r : (mk E V pc).readReg64 (Reg.fromZRBits 0x01#5) = 0#64 := by
    show (mk E V pc).readReg .W64 (.gpr 1#5) = 0#64
    exact (r64_q809l E V pc 1#5 (by decide)).trans h
  have z : mapSimdLanes true 8 0#128 (fun _ => BitVec.zeroExtend 128 0#64 &&& 1#128 <<< 8 - 1#128)
      = 0#128 := by decide +kernel
  simp (config := { decide := true }) only [execInstPure, r, Bool.false_eq_true, if_false, if_true]
  rw [z]
  rfl

theorem ex_umov (E : State) (V : Vw) (pc : BitVec 64) (h : V.v 0#5 = 0#128) :
    execInstPure (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) (mk E V pc)
      = mk E (setR V 1#5 0#64) (pc + 4#64) := by
  have r : (mk E V pc).readVReg128 0x00#5 = 0#128 := h
  simp (config := { decide := true }) only [execInstPure, r, Bool.false_eq_true, if_false, if_true]
  rfl

theorem ex_tbz (E : State) (V : Vw) (pc off tgt : BitVec 64) (bit : Nat) (c : Bool)
    (h : (V.r 2#5).getLsbD bit = c) (ht : tgt = if c = false then pc + off else pc + 4#64) :
    execInstPure (.tbz .W32 false (.gpr 2#5) bit off) (mk E V pc) = mk E V tgt := by
  have r : (mk E V pc).readReg64 (.gpr 2#5) = V.r 2#5 := r64_q809l E V pc 2#5 (by decide)
  simp only [execInstPure, r, h]
  cases c
  · simp only [if_true] at ht; rw [ht]; rfl
  · simp only [Bool.true_eq_false, if_false] at ht; rw [ht]; rfl

theorem ex_cbz_no (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (z : V.r n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) (mk E V pc) = mk E V (pc + 4#64) := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = V.r n := r64_q809l E V pc n h
  simp only [execInstPure, e]
  have : (V.r n == 0#64) = false := by simpa using z
  simp only [this, Bool.false_eq_true, if_false]
  rfl

theorem ex_add04 (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) (mk E V pc)
      = mk E (setR V 4#5 (V.r 0#5 + V.r 2#5)) (pc + 4#64) :=
  ex_add64 E V pc (pc + 4#64) 4#5 0#5 2#5 (by decide) (by decide) (by decide) rfl

theorem hi_no (a b : Nat) (h : a < b) (hb : b < 2 ^ 64) :
    ConditionHolds .HI (cmpf (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  have c : (cmpf (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).c = false := by
    rw [cmpf_c_q809l, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  show ((cmpf _ _).c && !(cmpf _ _).z) = false
  rw [c]; rfl

theorem cs_no (a b : Nat) (h : a < b) (hb : b < 2 ^ 64) :
    ConditionHolds .CS (cmpf (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  show (cmpf _ _).c = false
  rw [cmpf_c_q809l, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  exact decide_eq_false (by omega)

theorem end_off (D : BitVec 64) (L s : Nat) (h : s ≤ L) :
    D + BitVec.ofNat 64 L + (-(BitVec.ofNat 64 s)) = at_ D (L - s) := by
  have e : BitVec.ofNat 64 L = BitVec.ofNat 64 (L - s) + BitVec.ofNat 64 s := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  unfold at_
  rw [e, ← BitVec.add_assoc, BitVec.add_assoc (D + _), BitVec.add_right_neg, BitVec.add_zero]

set_option maxHeartbeats 4000000 in
theorem memsetZ {E : Bool → State} (hR : Run E s₀) (D ret : BitVec 64) (L : Nat) (h1 : 1 ≤ L)
    (h14 : L ≤ 14) (V : Bool → Vw) (hV : ∀ b, MemsetPre (V b) D ret L)
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, MemsetOut (V b) (W b) D L) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100d800#64) Q := by
  have cd : ∀ b (m : Memory), Wrote (InRange D L) (V b).m m → Code m := fun b m w =>
    code_wrote_q809l (hV b).code w (fun x hx => by
      have bd := (hV b).bnd
      unfold InRange at hx
      have e : x = D + BitVec.ofNat 64 (x.toNat - D.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        rw [toNat_add_of_q809l D _ (by omega)]; omega
      rw [e]
      exact (hV b).rw _ (by omega))
  have c0 : ∀ b, Code (V b).m := fun b => (hV b).code
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setVr (V b) 0#5 0#128 := ⟨_, rfl⟩
  refine kpure_q809l hR V1 0x100d800#64 0x100d804#64 0xc800
    (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) (by decide +kernel) c0 (hra _ (by decide))
    (fun b => by rw [hV1]; exact ex_dup (E b) (V b) _ (hV b).x1) ?_
  obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => setR (V1 b) 4#5 (D + BitVec.ofNat 64 L) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V2 0x100d804#64 0x100d808#64 0xc804
    (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [hV1]; exact c0 b) (hra _ (by decide))
    (fun b => by
      have e0 : (V1 b).r 0#5 = D := by rw [hV1]; exact (hV b).x0
      have e2 : (V1 b).r 2#5 = BitVec.ofNat 64 L := by rw [hV1]; exact (hV b).x2
      have x := ex_add04 (E b) (V1 b) 0x100d804#64
      rw [e0, e2] at x
      rw [x, hV2]; rfl) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b =>
      setPs (V2 b) (cmpf (BitVec.ofNat 64 L) (BitVec.ofNat 64 96)) := ⟨_, rfl⟩
  have V2x2 : ∀ b, (V2 b).r 2#5 = BitVec.ofNat 64 L := fun b => by
    rw [hV2, hV1]; exact (hV b).x2
  have V2m : ∀ b, (V2 b).m = (V b).m := fun b => by rw [hV2, hV1]; rfl
  refine kpure_q809l hR V3 0x100d808#64 0x100d80c#64 0xc808
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x060#12 false) (by decide +kernel)
    (fun b => by rw [V2m]; exact c0 b) (hra _ (by decide))
    (fun b => by
      have x := ex_cmpi_q809l (E b) (V2 b) 0x100d808#64 2#5 0x060#12 (by decide)
      rw [V2x2] at x
      rw [x, hV3]; rfl) ?_
  have V3m : ∀ b, (V3 b).m = (V b).m := fun b => by rw [hV3]; exact V2m b
  refine kpure_q809l hR V3 0x100d80c#64 0x100d810#64 0xc80c
    (.bCond .HI 0x0000000000000074#64) (by decide +kernel)
    (fun b => by rw [V3m]; exact c0 b) (hra _ (by decide))
    (fun b => ex_bcond_q809l (E b) (V3 b) _ _ _ .HI false
      (by rw [hV3]; exact hi_no L 96 (by omega) (by omega)) (by decide)) ?_
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b =>
      setPs (V3 b) (cmpf (BitVec.ofNat 64 L) (BitVec.ofNat 64 16)) := ⟨_, rfl⟩
  refine kpure_q809l hR V4 0x100d810#64 0x100d814#64 0xc810
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false) (by decide +kernel)
    (fun b => by rw [V3m]; exact c0 b) (hra _ (by decide))
    (fun b => by
      have x := ex_cmpi_q809l (E b) (V3 b) 0x100d810#64 2#5 0x010#12 (by decide)
      rw [show (V3 b).r 2#5 = BitVec.ofNat 64 L by rw [hV3]; exact V2x2 b] at x
      rw [x, hV4]; rfl) ?_
  have V4m : ∀ b, (V4 b).m = (V b).m := fun b => by rw [hV4]; exact V3m b
  refine kpure_q809l hR V4 0x100d814#64 0x100d818#64 0xc814
    (.bCond .CS 0x0000000000000040#64) (by decide +kernel)
    (fun b => by rw [V4m]; exact c0 b) (hra _ (by decide))
    (fun b => ex_bcond_q809l (E b) (V4 b) _ _ _ .CS false
      (by rw [hV4]; exact cs_no L 16 (by omega) (by omega)) (by decide)) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => setR (V4 b) 1#5 0#64 := ⟨_, rfl⟩
  refine kpure_q809l hR V5 0x100d818#64 0x100d81c#64 0xc818
    (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) (by decide +kernel)
    (fun b => by rw [V4m]; exact c0 b) (hra _ (by decide))
    (fun b => by
      rw [hV5]; exact ex_umov (E b) (V4 b) _ (by rw [hV4, hV3, hV2, hV1]; rfl)) ?_
  have V5m : ∀ b, (V5 b).m = (V b).m := fun b => by rw [hV5]; exact V4m b
  have V5x0 : ∀ b, (V5 b).r 0#5 = D := fun b => by
    rw [hV5, hV4, hV3, hV2, hV1]; exact (hV b).x0
  have V5x1 : ∀ b, (V5 b).r 1#5 = 0#64 := fun b => by rw [hV5]; rfl
  have V5x2 : ∀ b, (V5 b).r 2#5 = BitVec.ofNat 64 L := fun b => by
    rw [hV5, hV4, hV3, hV2, hV1]; exact (hV b).x2
  have V5x4 : ∀ b, (V5 b).r 4#5 = D + BitVec.ofNat 64 L := fun b => by
    rw [hV5, hV4, hV3, hV2]; rfl
  have V5x30 : ∀ b, (V5 b).r 30#5 = ret := fun b => by
    rw [hV5, hV4, hV3, hV2, hV1]; exact (hV b).x30
  have out : ∀ (b : Bool) (m' : Memory), Wrote (InRange D L) (V b).m m' →
      (∀ j, j < L → m'.read8 (at_ D j) = 0#8) → MemsetOut (V b) (setM (V5 b) m') D L := by
    intro b m' w z
    refine ⟨fun j h1 h4 => ?_, ?_, fun i hi => ?_, w, z⟩
    · rw [hV5, hV4, hV3, hV2, hV1]
      simp only [setM_r, setR_r, setPs_r, setVr_r, set, if_neg h1, if_neg h4]
    · rw [hV5, hV4, hV3, hV2, hV1]; rfl
    · rw [hV5, hV4, hV3, hV2, hV1]
      show (if i = 0#5 then (0#128 : BitVec 128) else (V b).v i) = _
      rw [if_neg hi]
  have x2bit : ∀ b (i : Nat), ((V5 b).r 2#5).getLsbD i = (BitVec.ofNat 64 L).getLsbD i :=
    fun b i => by rw [V5x2]
  have bit : ∀ i, i < 64 → (BitVec.ofNat 64 L).getLsbD i = L.testBit i := fun i hi => by
    rw [BitVec.getLsbD_ofNat]; simp [hi]
  have rd1 : ∀ b (j : Nat) (m : Memory), (setM (V5 b) m).r 1#5 = 0#64 := fun b _ _ => V5x1 b
  -- the common tail: two overlapping stores and `ret`
  have pair : ∀ (sz : MemWidth) (p1 p2 p3 : BitVec 64) (o1 o2 o3 : Nat) (off : BitVec 64)
      (addr1 addr2 : AddrMode),
      (addr1 = .Offset (.gpr 0#5) 0#64 ∨ addr1 = .UnscaledOffset (.gpr 0#5) 0#64) →
      (addr2 = .Offset (.gpr 4#5) off ∨ addr2 = .UnscaledOffset (.gpr 4#5) off) →
      off = -(BitVec.ofNat 64 sz.bytes) → sz.bytes ≤ L → L ≤ 2 * sz.bytes →
      decode (word o1) = some (.str sz (.gpr 1#5) addr1) →
      decode (word o2) = some (.str sz (.gpr 1#5) addr2) →
      decode (word o3) = some (.ret (.gpr 30#5)) →
      p1 = BitVec.ofNat 64 (0x1001000 + o1) → p2 = p1 + 4#64 → p3 = p2 + 4#64 →
      p2 = BitVec.ofNat 64 (0x1001000 + o2) → p3 = BitVec.ofNat 64 (0x1001000 + o3) →
      0x1006000 ≤ p1.toNat → 0x1006000 ≤ p2.toNat → 0x1006000 ≤ p3.toNat →
      o1 + 4 ≤ 0xe000 ∧ (o1 + 4 ≤ 0x704 ∨ 0x197c ≤ o1) → o1 % 4 = 0 → o2 + 4 ≤ 0xe000 ∧ (o2 + 4 ≤ 0x704 ∨ 0x197c ≤ o2) → o2 % 4 = 0 → o3 + 4 ≤ 0xe000 ∧ (o3 + 4 ≤ 0x704 ∨ 0x197c ≤ o3) →
      o3 % 4 = 0 →
      Reach k s₀ (fun b => mk (E b) (V5 b) p1) Q := by
    intro sz p1 p2 p3 o1 o2 o3 off addr1 addr2 ha1 ha2 hoff hs1 hs2 d1 d2 d3 e1 e12 e23 e2 e3
      g1 g2 g3 q1 r1 q2 r2 q3 r3
    have szb : sz.bytes ≤ 8 := by cases sz <;> simp [MemWidth.bytes]
    obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b => zeroW sz (V b).m (at_ D 0) := ⟨_, rfl⟩
    have w1 : ∀ b, Wrote (InRange D L) (V b).m (M1 b) := fun b => by
      rw [hM1]; exact zwr sz _ D (hV b).bnd 0 L (by omega) (by omega) (hV b).rw
    have az : at_ D 0 = D := BitVec.add_zero _
    refine kstr_q809l hR p1 p2 o1 sz (.gpr 1#5) 0#5 0#64 (at_ D 0) addr1 ha1 (fun _ => 0#64) M1 d1
      (fun b => by rw [V5m]; exact c0 b) (hra _ g1) rfl
      (fun b => by rw [V5x0, az, BitVec.add_zero])
      (fun b => (r64_q809l (E b) (V5 b) _ 1#5 (by decide)).trans (V5x1 b))
      (fun b => by
        rw [V5m]; exact rwN_sub (hV b).rw 0 sz.bytes (by omega))
      (fun b => by rw [hM1, V5m]; rfl) ?_ e1 e12 q1 r1
    obtain ⟨M2, hM2⟩ : ∃ M2 : Bool → Memory, M2 = fun b =>
        zeroW sz (M1 b) (at_ D (L - sz.bytes)) := ⟨_, rfl⟩
    refine kstr_q809l hR (V := fun b => setM (V5 b) (M1 b)) p2 p3 o2 sz (.gpr 1#5) 4#5 off
      (at_ D (L - sz.bytes)) addr2 ha2 (fun _ => 0#64) M2 d2
      (fun b => cd b _ (w1 b)) (hra _ g2) rfl
      (fun b => by
        show (V5 b).r 4#5 + off = _
        rw [V5x4, hoff]; exact end_off D L _ hs1)
      (fun b => (r64_q809l (E b) (setM (V5 b) (M1 b)) _ 1#5 (by decide)).trans (V5x1 b))
      (fun b => by
        exact (w1 b).rwN_q809l (rwN_sub (hV b).rw (L - sz.bytes) sz.bytes (by omega)))
      (fun b => by rw [hM2]; rfl) ?_ e2 e23 q2 r2
    have two : ∀ b, Wrote (InRange D L) (V b).m (M2 b) ∧ ∀ j, j < L → (M2 b).read8 (at_ D j) = 0#8 :=
      fun b => by
        rw [hM2, hM1]
        exact two_zero sz (V b).m D (hV b).bnd L hs1 hs2 h14 (hV b).rw
    refine kpure_q809l hR (fun b => setM (V5 b) (M2 b)) p3 ret o3 (.ret (.gpr 30#5)) d3
      (fun b => cd b _ (two b).1) (hra _ g3)
      (fun b => (ex_ret_q809l (E b) (setM (V5 b) (M2 b)) p3 30#5 (by decide)).trans
        (congrArg (mk (E b) _) (V5x30 b)))
      (cont _ (fun b => out b _ (two b).1 (two b).2)) e3 q3 r3
  by_cases c8 : 8 ≤ L
  · refine kpure_q809l hR V5 0x100d81c#64 0x100d820#64 0xc81c (.tbz .W32 false (.gpr 2#5) 3 0x14#64)
      (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
      (fun b => ex_tbz (E b) (V5 b) _ _ _ 3 true (by
        rw [x2bit, bit 3 (by omega)]
        have : L = 8 ∨ L = 9 ∨ L = 10 ∨ L = 11 ∨ L = 12 ∨ L = 13 ∨ L = 14 := by omega
        rcases this with h | h | h | h | h | h | h <;> rw [h] <;> rfl) (by decide)) ?_
    exact pair .X64 0x100d820#64 0x100d824#64 0x100d828#64 0xc820 0xc824 0xc828 (-(8#64)) _ _
      (.inl rfl) (.inr rfl) rfl c8 (by show L ≤ 2 * 8; omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b3 : (BitVec.ofNat 64 L).getLsbD 3 = false := by
    rw [bit 3 (by omega)]; exact Nat.testBit_lt_two_pow (by omega)
  refine kpure_q809l hR V5 0x100d81c#64 0x100d830#64 0xc81c (.tbz .W32 false (.gpr 2#5) 3 0x14#64)
    (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
    (fun b => ex_tbz (E b) (V5 b) _ _ _ 3 false (by rw [x2bit]; exact b3) (by decide)) ?_
  by_cases c4 : 4 ≤ L
  · refine kpure_q809l hR V5 0x100d830#64 0x100d834#64 0xc830 (.tbz .W32 false (.gpr 2#5) 2 0x10#64)
      (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
      (fun b => ex_tbz (E b) (V5 b) _ _ _ 2 true (by
        rw [x2bit, bit 2 (by omega)]
        have : L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> rfl) (by decide)) ?_
    exact pair .W32 0x100d834#64 0x100d838#64 0x100d83c#64 0xc834 0xc838 0xc83c (-(4#64)) _ _
      (.inl rfl) (.inr rfl) rfl c4 (by show L ≤ 2 * 4; omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 : (BitVec.ofNat 64 L).getLsbD 2 = false := by
    rw [bit 2 (by omega)]; exact Nat.testBit_lt_two_pow (by omega)
  refine kpure_q809l hR V5 0x100d830#64 0x100d840#64 0xc830 (.tbz .W32 false (.gpr 2#5) 2 0x10#64)
    (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
    (fun b => ex_tbz (E b) (V5 b) _ _ _ 2 false (by rw [x2bit]; exact b2) (by decide)) ?_
  have nz : ∀ b, (V5 b).r 2#5 ≠ 0#64 := fun b => by
    rw [V5x2]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    simp at this; omega
  refine kpure_q809l hR V5 0x100d840#64 0x100d844#64 0xc840 (.cbz .W64 false (.gpr 2#5) 0x10#64)
    (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
    (fun b => ex_cbz_no (E b) (V5 b) _ _ 2#5 (by decide) (nz b)) ?_
  obtain ⟨M1, hM1⟩ : ∃ M1 : Bool → Memory, M1 = fun b => zeroW .B8 (V b).m (at_ D 0) := ⟨_, rfl⟩
  have w1 : ∀ b, Wrote (InRange D L) (V b).m (M1 b) := fun b => by
    rw [hM1]; exact zwr .B8 _ D (hV b).bnd 0 L (by show 0 + 1 ≤ L; omega) (by omega) (hV b).rw
  have z1 : ∀ b, (M1 b).read8 (at_ D 0) = 0#8 := fun b => by
    rw [hM1]
    show (zeroW .B8 (V b).m (at_ D 0)).read8 (at_ D 0) = 0#8
    rw [zr .B8 _ D 0 0 (by omega) (by omega), if_pos (by simp [MemWidth.bytes])]
  have az : at_ D 0 = D := BitVec.add_zero _
  refine kstr_q809l hR 0x100d844#64 0x100d848#64 0xc844 .B8 (.gpr 1#5) 0#5 0#64 (at_ D 0) _ (.inl rfl)
    (fun _ => 0#64) M1 (by decide +kernel) (fun b => by rw [V5m]; exact c0 b) (hra _ (by decide))
    rfl (fun b => by rw [V5x0, az, BitVec.add_zero])
    (fun b => (r64_q809l (E b) (V5 b) _ 1#5 (by decide)).trans (V5x1 b))
    (fun b => by rw [V5m]; exact rwN_sub (hV b).rw 0 1 (by omega))
    (fun b => by rw [hM1, V5m]; rfl) ?_
  by_cases c2 : 2 ≤ L
  · refine kpure_q809l hR (fun b => setM (V5 b) (M1 b)) 0x100d848#64 0x100d84c#64 0xc848
      (.tbz .W32 false (.gpr 2#5) 1 0x8#64) (by decide +kernel) (fun b => cd b _ (w1 b))
      (hra _ (by decide))
      (fun b => ex_tbz (E b) (setM (V5 b) (M1 b)) _ _ _ 1 true (by
        show ((V5 b).r 2#5).getLsbD 1 = true
        rw [x2bit, bit 1 (by omega)]
        have : L = 2 ∨ L = 3 := by omega
        rcases this with h | h <;> rw [h] <;> rfl) (by decide)) ?_
    obtain ⟨M2, hM2⟩ : ∃ M2 : Bool → Memory, M2 = fun b =>
        zeroW .H16 (M1 b) (at_ D (L - 2)) := ⟨_, rfl⟩
    refine kstr_q809l hR (V := fun b => setM (V5 b) (M1 b)) 0x100d84c#64 0x100d850#64 0xc84c .H16
      (.gpr 1#5) 4#5 (-(2#64)) (at_ D (L - 2)) _ (.inr rfl) (fun _ => 0#64) M2 (by decide +kernel)
      (fun b => cd b _ (w1 b)) (hra _ (by decide)) rfl
      (fun b => by
        show (V5 b).r 4#5 + _ = _
        rw [V5x4]; exact end_off D L 2 c2)
      (fun b => (r64_q809l (E b) (setM (V5 b) (M1 b)) _ 1#5 (by decide)).trans (V5x1 b))
      (fun b => by exact (w1 b).rwN_q809l (rwN_sub (hV b).rw (L - 2) 2 (by omega)))
      (fun b => by rw [hM2]; rfl) ?_
    have w2 : ∀ b, Wrote (InRange D L) (V b).m (M2 b) := fun b => by
      rw [hM2]
      exact (w1 b).trans_q809l (zwr .H16 _ D (hV b).bnd _ L (by show L - 2 + 2 ≤ L; omega) (by omega)
        ((w1 b).rwN_q809l (hV b).rw))
    have z2 : ∀ b j, j < L → (M2 b).read8 (at_ D j) = 0#8 := fun b j hj => by
      rw [hM2]
      show (zeroW .H16 (M1 b) (at_ D (L - 2))).read8 (at_ D j) = 0#8
      rw [zr .H16 _ D _ j (by omega) (by omega)]
      split
      · rfl
      · rename_i h
        simp only [MemWidth.bytes] at h
        rw [show j = 0 by omega]; exact z1 b
    refine kpure_q809l hR (fun b => setM (V5 b) (M2 b)) 0x100d850#64 ret 0xc850 (.ret (.gpr 30#5))
      (by decide +kernel) (fun b => cd b _ (w2 b)) (hra _ (by decide))
      (fun b => (ex_ret_q809l (E b) (setM (V5 b) (M2 b)) _ 30#5 (by decide)).trans
        (congrArg (mk (E b) _) (V5x30 b)))
      (cont _ (fun b => out b _ (w2 b) (z2 b)))
  have L1 : L = 1 := by omega
  refine kpure_q809l hR (fun b => setM (V5 b) (M1 b)) 0x100d848#64 0x100d850#64 0xc848
    (.tbz .W32 false (.gpr 2#5) 1 0x8#64) (by decide +kernel) (fun b => cd b _ (w1 b))
    (hra _ (by decide))
    (fun b => ex_tbz (E b) (setM (V5 b) (M1 b)) _ _ _ 1 false (by
      show ((V5 b).r 2#5).getLsbD 1 = false
      rw [x2bit, bit 1 (by omega), L1]; rfl) (by decide)) ?_
  refine kpure_q809l hR (fun b => setM (V5 b) (M1 b)) 0x100d850#64 ret 0xc850 (.ret (.gpr 30#5))
    (by decide +kernel) (fun b => cd b _ (w1 b)) (hra _ (by decide))
    (fun b => (ex_ret_q809l (E b) (setM (V5 b) (M1 b)) _ 30#5 (by decide)).trans
      (congrArg (mk (E b) _) (V5x30 b)))
    (cont _ (fun b => out b _ (w1 b) (fun j hj => by
      rw [show j = 0 by omega]; exact z1 b)))

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd2
/-!
# q772 Poly1305: the second half of `update`, from `0x1006338`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_movz0 (E : State) (V : Vw) (pc : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mk E V pc)
      = mk E (setR V d 0#64) (pc + 4#64) := by
  have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
  have s : shiftVal .W64 (0#64 : BitVec 64) .LSL 0 = 0#64 := by decide
  simp only [execInstPure, execLogicalShift, z, s, evalLogical, BitVec.or_self]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyPart
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q772 Poly1305: the partial-block call of `poly1305_update` (from `finish`)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kldpW_sp {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 32)
    (hdec : decode (word o) = some (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 4 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 4#64) 4 = true)
    (hv1 : ∀ b, (V b).m.read32 ea = v1 b) (hv2 : ∀ b, (V b).m.read32 (ea + 4#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b)
      (setR (setR (V b) d1 (zx (v1 b))) d2 (zx (v2 b))) pc') Q)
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
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 4 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 4#64) 4 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .W32 false a
      = zx ((V b).m.read32 a) := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 4, .memRead (ea + 4#64) 4] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    show _ = mk (E b) _ (pcv + 4#64)
    have z : ∀ x : BitVec 32, ((zx x).truncate 32).zeroExtend 64 = zx x :=
      fun x => congrArg zx (lo32_zx_q809l x)
    simp only [z]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem ex_addsp0 (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x000#12 false) (mk E V pc)
      = mk E (setR V 9#5 V.sp) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  have z : (BitVec.zeroExtend 64 (0x000#12) : BitVec 64) = 0#64 := by decide
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64, z,
    BitVec.add_zero]
  exact w64 E V pc (pc + 4#64) 9#5 _ (by decide) rfl

theorem ex_movw1 (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) (mk E V pc)
      = mk E (setR V 1#5 0#64) (pc + 4#64) := by
  have z : (mk E V pc).readReg .W32 .xzr = 0#64 := rfl
  have s : shiftVal .W32 (0#64 : BitVec 64) .LSL 0 = 0#64 := by decide
  simp only [execInstPure, execLogicalShift, z, s, evalLogical, BitVec.or_self]
  exact w32 E V pc (pc + 4#64) 1#5 _ (by decide) rfl

theorem ex_subsr (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 10#5) (.gpr 2#5) .LSL 0) (mk E V pc)
      = mk E (setPs (setR V 10#5 (V.r 10#5 - V.r 2#5)) (cmpf (V.r 10#5) (V.r 2#5))) (pc + 4#64) := by
  have s : shiftVal .W64 (V.r 2#5) .LSL 0 = V.r 2#5 := by
    show V.r 2#5 <<< (0 % 64) = V.r 2#5
    exact BitVec.shiftLeft_zero _
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc 10#5 (by decide),
    r64_q809l E V pc 2#5 (by decide), s, evalAddSub, Bool.false_eq_true, if_false, if_true,
    CpuState.writeReg, CpuState.writeReg64, show ((10#5 : BitVec 5) == 31#5) = false by decide,
    sub_res]
  rfl

theorem ex_cselz (E : State) (V : Vw) (pc : BitVec 64) (h : ConditionHolds .CC V.ps = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr 9#5) .xzr (.gpr 10#5) .CC) (mk E V pc)
      = mk E (setR V 9#5 (V.r 10#5)) (pc + 4#64) := by
  have hc' : ConditionHolds .CC (mk E V pc).pstate = false := h
  simp only [execInstPure, execCondSelect, hc', r64_q809l E V pc 10#5 (by decide), Bool.false_eq_true,
    if_false]
  exact w64 E V pc (pc + 4#64) 9#5 _ (by decide) rfl

theorem ex_b (E : State) (V : Vw) (pc off : BitVec 64) :
    execInstPure (.b off) (mk E V pc) = mk E V (pc + off) := rfl

theorem le_zeros (a : List (BitVec 8)) (n : Nat) :
    leBytesToNum (a ++ List.replicate n 0#8) = leBytesToNum a := by
  have z : ∀ n, leBytesToNum (List.replicate n 0#8) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      show (0#8).toNat + 256 * leBytesToNum (List.replicate n 0#8) = 0
      rw [ih]; rfl
  induction a with
  | nil => exact z n
  | cons x a ih =>
    show x.toNat + 256 * leBytesToNum (a ++ List.replicate n 0#8) = x.toNat + 256 * leBytesToNum a
    rw [ih]

/-- The bytes of the padded last block. -/
theorem pad_bytes (M m : Memory) (T src : BitVec 64) (used : Nat) (h1 : used ≤ 15)
    (h : ∀ j, j < 16 → M.read8 (at_ T j)
      = if j < used then m.read8 (at_ src j) else if j = used then 1#8 else 0#8) :
    ChachaPolyCt.readBytes M T 16
      = (ChachaPolyCt.readBytes m src used ++ [1#8]) ++ List.replicate (15 - used) 0#8 := by
  apply List.ext_getElem
  · simp only [bytes_length, List.length_append, List.length_singleton, List.length_replicate]
    omega
  · intro j hj _
    rw [bytes_length] at hj
    have e : (ChachaPolyCt.readBytes M T 16)[j]'(by rw [bytes_length]; exact hj)
        = M.read8 (at_ T j) := by
      unfold ChachaPolyCt.readBytes
      rw [List.getElem_map, List.getElem_range]; rfl
    rw [e, h j hj]
    simp only [List.getElem_append, List.length_append, bytes_length, List.length_singleton,
      List.getElem_replicate, List.getElem_singleton]
    by_cases a : j < used
    · rw [if_pos a, dif_pos (show j < used + 1 by omega), dif_pos a]
      unfold ChachaPolyCt.readBytes
      rw [List.getElem_map, List.getElem_range]; rfl
    · rw [if_neg a]
      by_cases c : j = used
      · rw [if_pos c, dif_pos (show j < used + 1 by omega), dif_neg a]
      · rw [if_neg c, dif_neg (show ¬ j < used + 1 by omega)]

theorem addT0_AB {h : L5} (hh : HB h) (t0 t1 t2 t3 : Nat) (h3 : t3 < 2 ^ 32) :
    AB (addT0 h t0 t1 t2 t3) := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hh
  constructor <;> simp only [addT0] <;> omega

theorem lv_addT0 (h : L5) (t0 t1 t2 t3 : Nat) (h0 : t0 < 2 ^ 32) (h1 : t1 < 2 ^ 32)
    (h2 : t2 < 2 ^ 32) (h3 : t3 < 2 ^ 32) :
    lv (addT0 h t0 t1 t2 t3) = lv h + (t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3) := by
  simp only [lv, addT0]
  omega

set_option maxHeartbeats 8000000 in
/-- `poly1305_update(B, B + 56, used)` with `1 ≤ used ≤ 15`: one padded block, then return. -/
theorem partCall {E : Bool → State} (hR : Run E s₀) (B S ret : BitVec 64) (used : Nat)
    (r h : Bool → L5) (V : Bool → Vw) (hV : ∀ b, PartIn (V b) B S ret used (r b) (h b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, ∃ h', PartOut (V b) (W b) B S used (r b) (h b) h') →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x1006390#64) Q := by
  suffices key : (∀ b, S.toNat ≤ (s₀ b).sp.toNat) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x1006390#64) Q by
    intro h0
    exact key (fun b => by have := h0 b; rw [show (mk (E b) (V b) 0x1006390#64).sp = S from (hV b).sp] at this; exact this) h0
  intro hSS
  have u1 := (hV false).u1
  have u2 := (hV false).u2
  have bb : B.toNat + 96 < 2 ^ 64 := (hV false).bm.bnd
  have lo : 0x30 ≤ S.toNat := (hV false).lo
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = S - 0x30#64 := ⟨_, rfl⟩
  have Tn : T.toNat = S.toNat - 48 := by
    rw [hT, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using lo))]; rfl
  have al : (T &&& 0b1111#64) = 0#64 := by
    have h1 := (hV false).al
    rw [align_iff] at h1
    rw [align_iff, Tn]; omega
  have Sl := S.isLt
  have tb : T.toNat + 48 < 2 ^ 64 := by omega
  have TS : T + 0x30#64 = S := by rw [hT]; exact BitVec.sub_add_cancel _ _
  have stk : ∀ b, RwN (V b).m T 48 := fun b => by rw [hT]; exact (hV b).stk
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
  have az : at_ T 0 = T := BitVec.add_zero _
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
  -- the source bytes
  have srcStk : ∀ j, j < used → ∀ b, ¬ Stk S (at_ (at_ B 56) j) := fun j hj b => by
    rw [show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j]
    exact (hV b).sB _ (by omega)
  have srcRd : ∀ b (m : Memory), Wrote (Stk S) (V b).m m → ∀ j, j < used →
      m.read8 (at_ (at_ B 56) j) = (V b).m.read8 (at_ (at_ B 56) j) ∧
        IsReadable m (at_ (at_ B 56) j) := fun b m w j hj => by
    refine ⟨w.rd _ (srcStk j hj b), readable_congr (w.perm _) (w.vm _) ?_⟩
    rw [show at_ (at_ B 56) j = at_ B (56 + j) from at_add_q809l B 56 j]
    have := (hV b).rwB (56 + j) (by omega)
    rw [at_add_q809l, Nat.zero_add] at this
    exact ⟨⟨_, this.1, rfl⟩, this.2⟩
  -- sub sp, sp, #0x30
  refine kpure_q809l hR (fun b => setSp (V b) T) 0x1006390#64 0x1006394#64 0x5390
    (.addSubImm .W64 .SUB .sp .sp 0x030#12 false) (by decide +kernel) cd0 (hra _ (by decide))
    (fun b => by rw [ex_subsp, (hV b).sp, ← hT]; rfl) ?_
    (hspf := fun b _ => by show T.toNat ≤ _; rw [Tn]; have := hSS b; omega)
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
  refine kpure_q809l hR (fun b => setR (setM (setSp (V b) T) (M1 b)) 19#5 (at_ B 56)) 0x1006398#64
    0x100639c#64 0x5398
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0) (by decide +kernel)
    (fun b => cdS b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide)]
      simp only [setM_r, setSp_r, (hV b).x1]; rfl) ?_
  obtain ⟨ps, hps⟩ : ∃ ps : Bool → PState,
      ps = fun b => (AddWithCarry64 ((V b).r 2#5) (~~~(16#64)) true).2 := ⟨_, rfl⟩
  refine kpure_q809l hR (fun b => { setR (setM (setSp (V b) T) (M1 b)) 19#5 (at_ B 56) with ps := ps b })
    0x100639c#64 0x10063a0#64 0x539c
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false) (by decide +kernel)
    (fun b => cdS b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      have e : (mk (E b) (setR (setM (setSp (V b) T) (M1 b)) 19#5 (at_ B 56)) 0x100639c#64).readReg
          .W64 (.gpr 2#5) = (V b).r 2#5 := r64_q809l _ _ _ _ (by decide)
      simp only [execInstPure, execAddSubImm, e, evalAddSub, Bool.false_eq_true, if_false, if_true,
        hps]
      rfl) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b =>
      setR { setR (setM (setSp (V b) T) (M1 b)) 19#5 (at_ B 56) with ps := ps b } 20#5 B := ⟨_, rfl⟩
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
    (fun b => (V3r b _ (by decide) (by decide)).trans (hV b).x30)
    (fun b => by rw [V3m]; exact (w1 b).rwN_q809l (sub b 16 8 (by omega)))
    (fun b => by rw [V3m, e8]; exact (w1 b).rwN_q809l (sub b 24 8 (by omega)))
    (fun b => by rw [hM2, V3m]) ?_
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b => setR (setM (V3 b) (M2 b)) 29#5 (T + 0x10#64) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V4 0x10063a8#64 0x10063ac#64 0x53a8
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x010#12 false) (by decide +kernel)
    (fun b => cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => by rw [ex_x29, hV4]; simp only [setM_sp, V3sp]; rfl) ?_
  have V4m : ∀ b, (V4 b).m = M2 b := fun b => by rw [hV4]; rfl
  have V4sp : ∀ b, (V4 b).sp = T := fun b => by rw [hV4]; exact V3sp b
  have V4v : ∀ b, (V4 b).v = (V b).v := fun b => by rw [hV4, hV3]; rfl
  have V4r : ∀ b (j : BitVec 5), j ≠ 19#5 → j ≠ 20#5 → j ≠ 29#5 → (V4 b).r j = (V b).r j :=
    fun b j h1 h2 h3 => by
      rw [hV4]; simp only [setR_r, set, if_neg h3, setM_r]; exact V3r b j h1 h2
  have V4x2 : ∀ b, (V4 b).r 2#5 = BitVec.ofNat 64 used := fun b => by
    rw [V4r b _ (by decide) (by decide) (by decide)]; exact (hV b).x2
  have V4x19 : ∀ b, (V4 b).r 19#5 = at_ B 56 := fun b => by rw [hV4, hV3]; rfl
  have V4x20 : ∀ b, (V4 b).r 20#5 = B := fun b => by rw [hV4, hV3]; rfl
  -- b.cc (taken)
  have usedNe : BitVec.ofNat 64 used ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    simp at this; omega
  refine kpure_q809l hR V4 0x10063ac#64 0x10064d8#64 0x53ac (.bCond .CC 0x12c#64) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => ex_bcond_q809l (E b) (V4 b) _ _ _ .CC true (by
        have : (V4 b).ps = cmpf (BitVec.ofNat 64 used) (BitVec.ofNat 64 16) := by
          rw [hV4, hV3, hps]
          show (AddWithCarry64 ((V b).r 2#5) _ true).2 = _
          rw [(hV b).x2]; rfl
        rw [this]
        show (!(cmpf _ _).c) = true
        rw [cmpf_c_q809l, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp; omega) (by decide)) ?_
  refine kpure_q809l hR V4 0x10064d8#64 0x10064dc#64 0x54d8
    (.cbz .W64 false (.gpr 2#5) 0xa4#64) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => ex_cbz_no (E b) (V4 b) _ _ 2#5 (by decide) (by rw [V4x2]; exact usedNe)) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => setR (setR (V4 b) 8#5 0#64) 9#5 T := ⟨_, rfl⟩
  refine kpure_q809l hR (fun b => setR (V4 b) 8#5 0#64) 0x10064dc#64 0x10064e0#64 0x54dc
    (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => ex_movz0 (E b) (V4 b) _ 8#5 (by decide)) ?_
  refine kpure_q809l hR V5 0x10064e0#64 0x10064e4#64 0x54e0
    (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x000#12 false) (by decide +kernel)
    (fun b => by show Code (V4 b).m; rw [V4m]; exact cdS b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_addsp0, hV5, setR_sp, V4sp]; rfl) ?_
  have V5m : ∀ b, (V5 b).m = M2 b := fun b => by rw [hV5]; exact V4m b
  have V5r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → (V5 b).r j = (V4 b).r j := fun b j h1 h2 => by
    rw [hV5]; simp only [setR_r, set, if_neg h1, if_neg h2]
  -- the copy loop
  have loop : ∀ (d i : Nat) (W : Bool → Vw), i + d + 1 = used →
      (∀ b, (W b).r 8#5 = BitVec.ofNat 64 i ∧
        (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → (W b).r j = (V5 b).r j) ∧
        (W b).sp = T ∧ (W b).v = (V b).v ∧ Wrote (InRange T i) (M2 b) (W b).m ∧
        ∀ j, j < i → (W b).m.read8 (at_ T j) = (V b).m.read8 (at_ (at_ B 56) j)) →
      (∀ X : Bool → Vw, (∀ b, (X b).r 8#5 = BitVec.ofNat 64 used ∧
        (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → (X b).r j = (V5 b).r j) ∧
        (X b).sp = T ∧ (X b).v = (V b).v ∧ Wrote (InRange T used) (M2 b) (X b).m ∧
        ∀ j, j < used → (X b).m.read8 (at_ T j) = (V b).m.read8 (at_ (at_ B 56) j)) →
        Reach k s₀ (fun b => mk (E b) (X b) 0x10064f8#64) Q) →
      Reach k s₀ (fun b => mk (E b) (W b) 0x10064e4#64) Q := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro i W hd hI done
      have tin : ∀ n, n ≤ 16 → ∀ x, InRange T n x → Stk S x := fun n hn x hx => by
        show InRange (S - 0x30#64) 48 x
        rw [← hT]; unfold InRange at hx ⊢; omega
      have wS : ∀ b n, n ≤ 16 → ∀ m, Wrote (InRange T n) (M2 b) m → Wrote (Stk S) (V b).m m :=
        fun b n hn m w => (w2 b).trans_q809l (w.mono (tin n hn))
      have cdW : ∀ b, Code (W b).m := fun b => cdS b _ (wS b i (by omega) _ (hI b).2.2.2.2.1)
      have rd := fun b => srcRd b _ (wS b i (by omega) _ (hI b).2.2.2.2.1) i (by omega)
      have x19 : ∀ b, (W b).r 19#5 = at_ B 56 := fun b => by
        rw [(hI b).2.1 _ (by decide) (by decide), V5r b _ (by decide) (by decide)]; exact V4x19 b
      have x9 : ∀ b, (W b).r 9#5 = T := fun b => by
        rw [(hI b).2.1 _ (by decide) (by decide), hV5]; rfl
      have x2 : ∀ b, (W b).r 2#5 = BitVec.ofNat 64 used := fun b => by
        rw [(hI b).2.1 _ (by decide) (by decide), V5r b _ (by decide) (by decide)]; exact V4x2 b
      refine kldrbR hR 0x10064e4#64 0x10064e8#64 0x54e4 10#5 19#5 8#5 (at_ (at_ B 56) i)
        (fun b => (V b).m.read8 (at_ (at_ B 56) i)) (by decide +kernel) cdW (hra _ (by decide))
        rfl rfl rfl (fun b => by rw [x19, (hI b).1]; rfl)
        (fun b => (rd b).2) (fun b => (rd b).1) ?_
      obtain ⟨M, hM⟩ : ∃ M : Bool → Memory, M = fun b => (W b).m.write8 (at_ T i)
          ((V b).m.read8 (at_ (at_ B 56) i)) := ⟨_, rfl⟩
      have rwT : ∀ b, IsRw (W b).m (at_ T i) := fun b => by
        have := (wS b i (by omega) _ (hI b).2.2.2.2.1).rwN_q809l (sub b i 1 (by omega)) 0 (by omega)
        rwa [BitVec.add_zero] at this
      have wr' : ∀ b, Wrote (InRange T (i + 1)) (M2 b) (M b) := fun b => by
        rw [hM]
        refine ((hI b).2.2.2.2.1.mono (B := InRange T (i + 1)) (fun x hx => ?_)).trans_q809l
          (Wrote.w8 _ (inRange_add T (i + 1) i (by omega) (by omega)) (rwT b))
        unfold InRange at hx ⊢; omega
      have rd' : ∀ b j, j < i + 1 → (M b).read8 (at_ T j) = (V b).m.read8 (at_ (at_ B 56) j) :=
        fun b j hj => by
          rw [hM]
          show ((W b).m.write8 (at_ T i) _).read8 (at_ T j) = _
          rw [read8_write8]
          by_cases e : j = i
          · subst e; rw [if_pos rfl]
          · rw [if_neg (fun he => e ((at_eq_at (by omega) (by omega)).mp he))]
            exact (hI b).2.2.2.2.2 j (by omega)
      refine kstrbR hR 0x10064e8#64 0x10064ec#64 0x54e8 10#5 9#5 8#5 (at_ T i)
        (fun b => (V b).m.read8 (at_ (at_ B 56) i)) M (by decide +kernel) cdW (hra _ (by decide))
        rfl rfl rfl
        (fun b => by
          simp (config := { decide := true }) only [setR_r, set, if_false, x9, (hI b).1]
          rfl)
        (fun b => by
          simp (config := { decide := true }) only [setR_r, set, if_true]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
          have := ((V b).m.read8 (at_ (at_ B 56) i)).isLt
          omega)
        (fun b => (wS b i (by omega) _ (hI b).2.2.2.2.1).rwN_q809l (sub b i 1 (by omega)))
        (fun b => by rw [hM]; rfl) ?_
      obtain ⟨W1, hW1⟩ : ∃ W1 : Bool → Vw, W1 = fun b =>
          setM (setR (W b) 10#5 (((V b).m.read8 (at_ (at_ B 56) i)).zeroExtend 64)) (M b) := ⟨_, rfl⟩
      rw [show (fun b => mk (E b)
          (setM (setR (W b) 10#5 (((V b).m.read8 (at_ (at_ B 56) i)).zeroExtend 64)) (M b))
            0x10064ec#64)
          = (fun b => mk (E b) (W1 b) 0x10064ec#64) from by funext b; rw [hW1]]
      have W1m : ∀ b, (W1 b).m = M b := fun b => by rw [hW1]; rfl
      have cd1 : ∀ b, Code (M b) := fun b => cdS b _ (wS b (i + 1) (by omega) _ (wr' b))
      obtain ⟨W2, hW2⟩ : ∃ W2 : Bool → Vw, W2 = fun b =>
          setR (W1 b) 8#5 (BitVec.ofNat 64 (i + 1)) := ⟨_, rfl⟩
      refine kpure_q809l hR W2 0x10064ec#64 0x10064f0#64 0x54ec
        (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false) (by decide +kernel)
        (fun b => by rw [W1m]; exact cd1 b) (hra _ (by decide))
        (fun b => by
          have x := ex_addi64 (E b) (W1 b) 0x10064ec#64 0x10064f0#64 8#5 8#5 rfl rfl (by decide)
            0x001#12
          rw [x, hW2]
          have e : (W1 b).r 8#5 = BitVec.ofNat 64 i := by
            rw [hW1]
            simp (config := { decide := true }) only [setM_r, setR_r, set, if_false]
            exact (hI b).1
          simp only [e]
          rw [BitVec.ofNat_add]; rfl) ?_
      obtain ⟨W3, hW3⟩ : ∃ W3 : Bool → Vw, W3 = fun b =>
          setPs (W2 b) (cmpf (BitVec.ofNat 64 used) (BitVec.ofNat 64 (i + 1))) := ⟨_, rfl⟩
      have W2m : ∀ b, (W2 b).m = M b := fun b => by rw [hW2]; exact W1m b
      have W2r : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 10#5 → (W2 b).r j = (W b).r j :=
        fun b j h8 h10 => by
          rw [hW2, hW1]; simp only [setR_r, setM_r, set, if_neg h8, if_neg h10]
      refine kpure_q809l hR W3 0x10064f0#64 0x10064f4#64 0x54f0
        (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
        (fun b => by rw [W2m]; exact cd1 b) (hra _ (by decide))
        (fun b => by
          rw [ex_cmpr _ _ _ _ _ (by decide) (by decide), hW3]
          rw [W2r b _ (by decide) (by decide), x2,
            show (W2 b).r 8#5 = BitVec.ofNat 64 (i + 1) by rw [hW2]; rfl]
          rfl) ?_
      have inv3 : ∀ b, (W3 b).r 8#5 = BitVec.ofNat 64 (i + 1) ∧
          (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → (W3 b).r j = (V5 b).r j) ∧
          (W3 b).sp = T ∧ (W3 b).v = (V b).v ∧ Wrote (InRange T (i + 1)) (M2 b) (W3 b).m ∧
          ∀ j, j < i + 1 → (W3 b).m.read8 (at_ T j) = (V b).m.read8 (at_ (at_ B 56) j) := by
        intro b
        have m3 : (W3 b).m = M b := by rw [hW3]; exact W2m b
        refine ⟨by rw [hW3, hW2]; rfl, fun j h8 h10 => ?_, ?_, ?_, m3 ▸ wr' b, m3 ▸ rd' b⟩
        · have : (W3 b).r j = (W2 b).r j := by rw [hW3]; rfl
          rw [this, W2r b j h8 h10]; exact (hI b).2.1 j h8 h10
        · rw [hW3, hW2, hW1]; exact (hI b).2.2.1
        · rw [hW3, hW2, hW1]; exact (hI b).2.2.2.1
      have hz : ConditionHolds .NE (cmpf (BitVec.ofNat 64 used) (BitVec.ofNat 64 (i + 1)))
          = decide (i + 1 < used) := by
        show (!(cmpf _ _).z) = _
        rw [cmpf_z]
        by_cases e : i + 1 = used
        · rw [e]; simp
        · have : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 (i + 1) := fun h => e (by
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
            omega)
          rw [decide_eq_false this, decide_eq_true (show i + 1 < used by omega)]; rfl
      refine kpure_q809l hR W3 0x10064f4#64 (if i + 1 < used then 0x10064e4#64 else 0x10064f8#64) 0x54f4
        (.bCond .NE 0xfffffffffffffff0#64) (by decide +kernel)
        (fun b => cdS b _ (wS b (i + 1) (by omega) _ (inv3 b).2.2.2.2.1)) (hra _ (by decide))
        (fun b => ex_bcond_q809l (E b) (W3 b) _ _ _ .NE (decide (i + 1 < used))
          (by rw [show (W3 b).ps = cmpf (BitVec.ofNat 64 used) (BitVec.ofNat 64 (i + 1)) by rw [hW3]; rfl]; exact hz)
          (by
            by_cases c : i + 1 < used
            · simp only [c, if_true, decide_true]; decide
            · simp only [c, if_false, decide_false, Bool.false_eq_true]; decide)) ?_
      by_cases c : i + 1 < used
      · rw [if_pos c]
        exact ih (d - 1) (by omega) (i + 1) W3 (by omega) inv3 done
      · rw [if_neg c]
        have e : i + 1 = used := by omega
        exact done W3 (fun b => by rw [← e]; exact inv3 b)
  refine loop (used - 1) 0 V5 (by omega) (fun b => ⟨by rw [hV5]; rfl, fun j _ _ => rfl,
    by rw [hV5]; exact V4sp b, by rw [hV5]; exact V4v b, by rw [V5m]; exact Wrote.refl_q809l _ _,
    fun j hj => by omega⟩) (fun X hX => ?_)
  -- the registers after the copy
  have x2X : ∀ b, (X b).r 2#5 = BitVec.ofNat 64 used := fun b => by
    rw [(hX b).2.1 _ (by decide) (by decide), V5r b _ (by decide) (by decide)]; exact V4x2 b
  have x9X : ∀ b, (X b).r 9#5 = T := fun b => by
    rw [(hX b).2.1 _ (by decide) (by decide), hV5]; rfl
  have kX : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → (X b).r j = (V4 b).r j :=
    fun b j h8 h9 h10 => by rw [(hX b).2.1 j h8 h10, V5r b j h8 h9]
  have tin : ∀ x, InRange T 16 x → Stk S x := fun x hx => by
    show InRange (S - 0x30#64) 48 x
    rw [← hT]; unfold InRange at hx ⊢; omega
  have wX : ∀ b m, Wrote (InRange T 16) (M2 b) m → Wrote (Stk S) (V b).m m :=
    fun b m w => (w2 b).trans_q809l (w.mono tin)
  have rwT : ∀ b m, Wrote (InRange T 16) (M2 b) m → ∀ c n, c + n ≤ 48 → RwN m (at_ T c) n :=
    fun b m w c n h => (wX b m w).rwN_q809l (sub b c n h)
  -- the join: the padded block is in `[sp, sp + 16)`
  have rest : ∀ Y : Bool → Vw, (∀ b, (Y b).sp = T ∧ (∀ i, i ≠ 0#5 → (Y b).v i = (V b).v i) ∧
        (∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 30#5 → (Y b).r j = (V4 b).r j) ∧
        Wrote (InRange T 16) (M2 b) (Y b).m ∧
        ∀ j, j < 16 → (Y b).m.read8 (at_ T j)
          = if j < used then (V b).m.read8 (at_ (at_ B 56) j)
            else if j = used then 1#8 else 0#8) →
      Reach k s₀ (fun b => mk (E b) (Y b) 0x1006530#64) Q := by
    intro Y hY
    have wY : ∀ b, Wrote (Stk S) (V b).m (Y b).m := fun b => wX b _ (hY b).2.2.2.1
    have cdY : ∀ b, Code (Y b).m := fun b => cdS b _ (wY b)
    obtain ⟨t, ht⟩ : ∃ t : Bool → Nat → Nat, t = fun b j => word4 (Y b).m T 0 j := ⟨_, rfl⟩
    have tl : ∀ b j, t b j < 2 ^ 32 := fun b j => by rw [ht]; exact BitVec.isLt _
    have tv : ∀ b (j c : Nat), c = 4 * j → (Y b).m.read32 (at_ T c) = BitVec.ofNat 32 (t b j) :=
      fun b j c e => by
        rw [ht, e]
        show _ = BitVec.ofNat 32 ((Y b).m.read32 (at_ T (16 * 0 + 4 * j))).toNat
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_zero, Nat.zero_add]
    have zr : ∀ n : Nat, n < 2 ^ 32 → zx (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := fun n hn => by
      rw [zx_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have x20Y : ∀ b, (Y b).r 20#5 = B := fun b => by
      rw [(hY b).2.2.1 _ (by decide) (by decide)]; exact V4x20 b
    have rdT : ∀ b c, c + 4 ≤ 16 → (Y b).m.canRead (at_ T c) 4 = true := fun b c hc =>
      canRead_rw_q809l (rwT b _ (hY b).2.2.2.1 c 4 (by omega))
    have nstk : ∀ b i, i < 96 → ¬ Stk S (at_ B i) := fun b i hi => (hV b).sB i hi
    have kB : ∀ b c, c + 4 ≤ 96 → (Y b).m.read32 (at_ B c) = (V b).m.read32 (at_ B c) :=
      fun b c hc => wrote_read32 (wY b) _ (fun i hi => by rw [at_add_q809l]; exact nstk b _ (by omega))
    have rwY : ∀ b, RwN (Y b).m (at_ B 0) 56 := fun b => (wY b).rwN_q809l (hV b).bm.rw
    have rdB : ∀ b c n, c + n ≤ 56 → (Y b).m.canRead (at_ B c) n = true := fun b c n hc => by
      refine canRead_rw_q809l (fun i hi => ?_)
      rw [at_add_q809l]
      have := rwY b (c + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this
    have e4 : ∀ c : Nat, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
    have t4 : ∀ c : Nat, at_ T c + 4#64 = at_ T (c + 4) := fun c => at_add_q809l T c 4
    -- ldp w8, w9, [sp] ; ldp w10, w11, [sp, #8]
    refine kldpW_sp hR 0x1006530#64 0x1006534#64 0x5530 8#5 9#5 0#64 (at_ T 0)
      (fun b => BitVec.ofNat 32 (t b 0)) (fun b => BitVec.ofNat 32 (t b 1)) (by decide +kernel)
      cdY (hra _ (by decide)) rfl rfl (fun b => by rw [(hY b).1]; exact al)
      (fun b => by rw [(hY b).1, az]; exact BitVec.add_zero _)
      (fun b => rdT b 0 (by omega)) (fun b => by rw [t4]; exact rdT b 4 (by omega))
      (fun b => tv b 0 0 rfl) (fun b => by rw [t4]; exact tv b 1 4 rfl) ?_
    refine kldpW_sp hR 0x1006534#64 0x1006538#64 0x5534 10#5 11#5 8#64 (at_ T 8)
      (fun b => BitVec.ofNat 32 (t b 2)) (fun b => BitVec.ofNat 32 (t b 3)) (by decide +kernel)
      cdY (hra _ (by decide)) rfl rfl (fun b => by rw [setR_sp, setR_sp, (hY b).1]; exact al)
      (fun b => by rw [setR_sp, setR_sp, (hY b).1]; rfl)
      (fun b => rdT b 8 (by omega)) (fun b => by rw [t4]; exact rdT b 12 (by omega))
      (fun b => tv b 2 8 rfl) (fun b => by rw [t4]; exact tv b 3 12 rfl) ?_
    -- ldp w13, w14, [x20, #36]
    refine kldpW_q809l hR 0x1006538#64 0x100653c#64 0x5538 13#5 14#5 20#5 36#64 (at_ B 36)
      (fun b => BitVec.ofNat 32 (h b).l0) (fun b => BitVec.ofNat 32 (h b).l1) (by decide +kernel)
      cdY (hra _ (by decide)) rfl rfl rfl
      (fun b => by
        simp (config := { decide := true }) only [setR_r, set, if_false, x20Y]; rfl)
      (fun b => rdB b 36 4 (by omega)) (fun b => by rw [e4]; exact rdB b 40 4 (by omega))
      (fun b => (kB b 36 (by omega)).trans (hV b).m36)
      (fun b => by rw [e4]; exact (kB b 40 (by omega)).trans (hV b).m40) ?_
    obtain ⟨Y1, hY1⟩ : ∃ Y1 : Bool → Vw, Y1 = fun b => setR (setR (setR (setR (setR (setR (Y b)
        8#5 (zx (BitVec.ofNat 32 (t b 0)))) 9#5 (zx (BitVec.ofNat 32 (t b 1))))
        10#5 (zx (BitVec.ofNat 32 (t b 2)))) 11#5 (zx (BitVec.ofNat 32 (t b 3))))
        13#5 (zx (BitVec.ofNat 32 (h b).l0))) 14#5 (zx (BitVec.ofNat 32 (h b).l1)) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (setR (setR (setR (setR (setR (Y b)
        8#5 (zx (BitVec.ofNat 32 (t b 0)))) 9#5 (zx (BitVec.ofNat 32 (t b 1))))
        10#5 (zx (BitVec.ofNat 32 (t b 2)))) 11#5 (zx (BitVec.ofNat 32 (t b 3))))
        13#5 (zx (BitVec.ofNat 32 (h b).l0))) 14#5 (zx (BitVec.ofNat 32 (h b).l1))) 0x100653c#64)
        = (fun b => mk (E b) (Y1 b) 0x100653c#64) from by funext b; rw [hY1]]
    have Y1m : ∀ b, (Y1 b).m = (Y b).m := fun b => by rw [hY1]; rfl
    -- orr x12, x8, x9, lsl #32
    have hraL : ∀ (o n len : Nat), 0x6000 ≤ o + 0x1000 → n < len → o + 4 * len ≤ 0x6000 → ∀ b,
        BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
      intro o n len h1 h2 h3 b
      refine hra _ ?_ b
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
    refine kblk_q809l hR [.logicalShift .W64 .ORR (.gpr 12#5) (.gpr 8#5) (.gpr 9#5) .LSL 32] (by decide)
      0x553c _ 0x100653c#64 0x1006540#64 (by decide +kernel)
      (fun b => by rw [Y1m]; exact cdY b)
      (fun n hn b => hraL 0x553c n _ (by decide) hn (by decide) b) (by decide) (by decide)
      (by decide) (by decide) ?_
    obtain ⟨Y2, hY2⟩ : ∃ Y2 : Bool → Vw, Y2 = fun b =>
        blk [.logicalShift .W64 .ORR (.gpr 12#5) (.gpr 8#5) (.gpr 9#5) .LSL 32] (Y1 b) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b)
        (blk [.logicalShift .W64 .ORR (.gpr 12#5) (.gpr 8#5) (.gpr 9#5) .LSL 32] (Y1 b))
        0x1006540#64) = (fun b => mk (E b) (Y2 b) 0x1006540#64) from by funext b; rw [hY2]]
    have Y2m : ∀ b, (Y2 b).m = (Y b).m := fun b => by
      rw [hY2]; simp only [blk, List.foldl_cons, List.foldl_nil]
      rw [s_orr32 _ _ _ _ (by decide) (by decide) (by decide)]; exact Y1m b
    have Y2x20 : ∀ b, (Y2 b).r 20#5 = B := fun b => by
      rw [hY2]; simp only [blk, List.foldl_cons, List.foldl_nil]
      rw [s_orr32 _ _ _ _ (by decide) (by decide) (by decide)]
      simp (config := { decide := true }) only [setR_r, set, if_false, hY1, x20Y]
    -- ldr w18, [x20, #44]
    refine kldrW_q809l hR 0x1006540#64 0x1006544#64 0x5540 18#5 20#5 44#64 (at_ B 44)
      (fun b => BitVec.ofNat 32 (h b).l2) (by decide +kernel)
      (fun b => by rw [Y2m]; exact cdY b) (hra _ (by decide)) rfl rfl
      (fun b => by rw [Y2x20]; rfl) (fun b => by rw [Y2m]; exact rdB b 44 4 (by omega))
      (fun b => by rw [Y2m]; exact (kB b 44 (by omega)).trans (hV b).m44) ?_
    -- and w8 ; orr x9 ; orr x10
    refine kblk_q809l hR [.logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 32,
        .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 32] (by decide)
      0x5544 _ 0x1006544#64 0x1006550#64 (by decide +kernel)
      (fun b => by rw [setR_m, Y2m]; exact cdY b)
      (fun n hn b => hraL 0x5544 n _ (by decide) hn (by decide) b) (by decide) (by decide)
      (by decide) (by decide) ?_
    obtain ⟨Y3, hY3⟩ : ∃ Y3 : Bool → Vw, Y3 = fun b => blk [
        .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 32,
        .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 32]
        (setR (Y2 b) 18#5 (zx (BitVec.ofNat 32 (h b).l2))) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (blk [
        .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .logicalShift .W64 .ORR (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 32,
        .logicalShift .W64 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 11#5) .LSL 32]
        (setR (Y2 b) 18#5 (zx (BitVec.ofNat 32 (h b).l2)))) 0x1006550#64)
        = (fun b => mk (E b) (Y3 b) 0x1006550#64) from by funext b; rw [hY3]]
    -- mov x2, xzr
    refine kpure_q809l hR (fun b => setR (Y3 b) 2#5 0#64) 0x1006550#64 0x1006554#64 0x5550
      (.logicalShift .W64 .ORR (.gpr 2#5) .xzr .xzr .LSL 0) (by decide +kernel)
      (fun b => by
        rw [hY3]
        simp (config := { decide := true }) only [blk, List.foldl_cons, List.foldl_nil, s_andi32_q809l,
          s_orr32, setR_m, Y2m]
        exact cdY b) (hra _ (by decide))
      (fun b => ex_movz0 (E b) (Y3 b) _ 2#5 (by decide)) ?_
    have Y3m : ∀ b, (Y3 b).m = (Y b).m := fun b => by
      rw [hY3]
      simp (config := { decide := true }) only [blk, List.foldl_cons, List.foldl_nil, s_andi32_q809l,
        s_orr32, setR_m, Y2m]
    have Y3x20 : ∀ b, (Y3 b).r 20#5 = B := fun b => by
      rw [hY3]
      simp (config := { decide := true }) only [blk, List.foldl_cons, List.foldl_nil, s_andi32_q809l,
        s_orr32, setR_r, set, if_false, Y2x20]
    -- ldp w0, w15, [x20, #48]
    refine kldpW_q809l hR 0x1006554#64 0x1006558#64 0x5554 0#5 15#5 20#5 48#64 (at_ B 48)
      (fun b => BitVec.ofNat 32 (h b).l3) (fun b => BitVec.ofNat 32 (h b).l4) (by decide +kernel)
      (fun b => by rw [setR_m, Y3m]; exact cdY b) (hra _ (by decide)) rfl rfl rfl
      (fun b => by simp (config := { decide := true }) only [setR_r, set, if_false, Y3x20]; rfl)
      (fun b => by rw [setR_m, Y3m]; exact rdB b 48 4 (by omega))
      (fun b => by rw [setR_m, Y3m, e4]; exact rdB b 52 4 (by omega))
      (fun b => by rw [setR_m, Y3m]; exact (kB b 48 (by omega)).trans (hV b).m48)
      (fun b => by rw [setR_m, Y3m, e4]; exact (kB b 52 (by omega)).trans (hV b).m52) ?_
    obtain ⟨Y4, hY4⟩ : ∃ Y4 : Bool → Vw, Y4 = fun b => setR (setR (setR (Y3 b) 2#5 0#64)
        0#5 (zx (BitVec.ofNat 32 (h b).l3))) 15#5 (zx (BitVec.ofNat 32 (h b).l4)) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (setR (setR (Y3 b) 2#5 0#64)
        0#5 (zx (BitVec.ofNat 32 (h b).l3))) 15#5 (zx (BitVec.ofNat 32 (h b).l4))) 0x1006558#64)
        = (fun b => mk (E b) (Y4 b) 0x1006558#64) from by funext b; rw [hY4]]
    have Y4m : ∀ b, (Y4 b).m = (Y b).m := fun b => by rw [hY4]; exact Y3m b
    refine kblk_q809l hR [.bitfield .W64 .UBFM (.gpr 16#5) (.gpr 12#5) 26 51,
        .bitfield .W64 .UBFM (.gpr 17#5) (.gpr 9#5) 20 45,
        .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 10#5) 14 39,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 15#5) (.gpr 11#5) .LSR 8,
        .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 16#5) (.gpr 14#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 17#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 1#5) .LSL 0] (by decide)
      0x5558 _ 0x1006558#64 0x1006578#64 (by decide +kernel)
      (fun b => by rw [Y4m]; exact cdY b)
      (fun n hn b => hraL 0x5558 n _ (by decide) hn (by decide) b) (by decide) (by decide)
      (by decide) (by decide) ?_
    obtain ⟨Z, hZ⟩ : ∃ Z : Bool → Vw, Z = fun b => blk [
        .bitfield .W64 .UBFM (.gpr 16#5) (.gpr 12#5) 26 51,
        .bitfield .W64 .UBFM (.gpr 17#5) (.gpr 9#5) 20 45,
        .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 10#5) 14 39,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 15#5) (.gpr 11#5) .LSR 8,
        .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 16#5) (.gpr 14#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 17#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 1#5) .LSL 0] (Y4 b) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (blk [
        .bitfield .W64 .UBFM (.gpr 16#5) (.gpr 12#5) 26 51,
        .bitfield .W64 .UBFM (.gpr 17#5) (.gpr 9#5) 20 45,
        .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 10#5) 14 39,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 15#5) (.gpr 11#5) .LSR 8,
        .addSubShift .W32 .ADD (.gpr 9#5) (.gpr 16#5) (.gpr 14#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 17#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 1#5) .LSL 0] (Y4 b)) 0x1006578#64)
        = (fun b => mk (E b) (Z b) 0x1006578#64) from by funext b; rw [hZ]]
    obtain ⟨a, ha⟩ : ∃ a : Bool → L5, a = fun b => addT0 (h b) (t b 0) (t b 1) (t b 2) (t b 3) :=
      ⟨_, rfl⟩
    have aab : ∀ b, AB (a b) := fun b => by rw [ha]; exact addT0_AB (hV b).hb _ _ _ _ (tl b 3)
    have S1 : ∀ b, (Z b).r 8#5 = BitVec.ofNat 64 (a b).l0 ∧
        (Z b).r 9#5 = BitVec.ofNat 64 (a b).l1 ∧ (Z b).r 10#5 = BitVec.ofNat 64 (a b).l2 ∧
        (Z b).r 11#5 = BitVec.ofNat 64 (a b).l3 ∧ (Z b).r 12#5 = BitVec.ofNat 64 (a b).l4 ∧
        (Z b).r 2#5 = 0#64 ∧
        (∀ j : BitVec 5, 19 ≤ j.toNat → (Z b).r j = (Y b).r j) ∧
        (Z b).m = (Y b).m ∧ (Z b).sp = (Y b).sp ∧ (Z b).v = (Y b).v := by
      intro b
      have t0 := tl b 0; have t1 := tl b 1; have t2 := tl b 2; have t3 := tl b 3
      obtain ⟨b0, b1, b2, b3, b4⟩ := (hV b).hb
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
      simp (config := { decide := true }) only [hZ, hY4, hY3, hY2, hY1, blk, List.foldl_cons,
        List.foldl_nil, s_orr32, s_andi32_q809l, s_add32_q809l, s_addlsr32, s_ubfx64]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, rfl, rfl, rfl⟩
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false,
          zr, t0, b0, ofNat_mask26, w8, ha, addT0, show (h b).l0 < 2 ^ 32 by omega]
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false,
          zr, t0, t1, pack, x17, show (h b).l1 < 2 ^ 32 by omega]
        rw [w9, ha]; simp only [addT0, Nat.add_comm]
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false,
          zr, t1, t2, pack, x13, show (h b).l2 < 2 ^ 32 by omega]
        rw [w10, ha]; simp only [addT0, Nat.add_comm]
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false,
          zr, t2, t3, pack, x14, show (h b).l3 < 2 ^ 32 by omega]
        rw [w11, ha]; simp only [addT0]
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false,
          zr, t3, w12, show (h b).l4 < 2 ^ 32 by omega]
        rw [ha]; simp only [addT0]
      case _ =>
        simp (config := { decide := true }) only [setR_r, set, if_true, if_false]
      case _ =>
        have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
        simp only [setR_r, set]
        simp only [if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
          if_neg (ne 2#5 (by decide)), if_neg (ne 8#5 (by decide)),
          if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)),
          if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)),
          if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)),
          if_neg (ne 18#5 (by decide))]
    -- b 0x1006410
    refine kpure_q809l hR Z 0x1006578#64 0x1006410#64 0x5578 (.b 0xfffffffffffffe98#64)
      (by decide +kernel) (fun b => by rw [(S1 b).2.2.2.2.2.2.2.1]; exact cdY b) (hra _ (by decide))
      (fun b => (ex_b (E b) (Z b) _ _).trans (congrArg (mk (E b) (Z b))
        (show (0x1006578#64 + 0xfffffffffffffe98#64 : BitVec 64) = 0x1006410#64 by decide))) ?_
    have Zm : ∀ b, (Z b).m = (Y b).m := fun b => (S1 b).2.2.2.2.2.2.2.1
    have x20Z : ∀ b, (Z b).r 20#5 = B := fun b => by
      rw [(S1 b).2.2.2.2.2.2.1 _ (by decide)]; exact x20Y b
    refine mulSeg_q809l hR Z B (fun b => (r b).l0) (fun b => (r b).l1) (fun b => (r b).l2)
      (fun b => (r b).l3) (fun b => (r b).l4) (fun b => (a b).l0) (fun b => (a b).l1)
      (fun b => (a b).l2) (fun b => (a b).l3) (fun b => (a b).l4) (fun b => ?_) hra (fun W hW => ?_)
    · have hb := (hV b).bm
      refine ⟨x20Z b, (S1 b).1, (S1 b).2.1, (S1 b).2.2.1, (S1 b).2.2.2.1, (S1 b).2.2.2.2.1,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Zm]; exact rwY b, by rw [Zm]; exact cdY b,
        hb.rb.b0, hb.rb.b1, hb.rb.b2, hb.rb.b3, hb.rb.b4, (aab b).b0, (aab b).b1, (aab b).b2,
        (aab b).b3, (aab b).b4⟩
      all_goals rw [Zm]
      exacts [(kB b 0 (by omega)).trans hb.m0, (kB b 4 (by omega)).trans hb.m4,
        (kB b 8 (by omega)).trans hb.m8, (kB b 12 (by omega)).trans hb.m12,
        (kB b 16 (by omega)).trans hb.m16, (kB b 20 (by omega)).trans hb.m20,
        (kB b 24 (by omega)).trans hb.m24, (kB b 28 (by omega)).trans hb.m28,
        (kB b 32 (by omega)).trans hb.m32]
    have W32 : ∀ b (m : Memory) (c : Nat) (v : BitVec 32), Wrote (HS B) (Y b).m m → 36 ≤ c →
        c + 4 ≤ 56 → Wrote (HS B) (Y b).m (m.write32 (at_ B c) v) := fun b m c v w h1 h2 =>
      w.trans_q809l (Wrote.w32_q809l v (inHS bb c h1 h2) (w.rwN_q809l (by
        intro i hi
        rw [at_add_q809l]
        have := rwY b (c + i) (by omega)
        rwa [at_add_q809l, Nat.zero_add] at this)))
    have w5 : ∀ b, Wrote (HS B) (Y b).m (W b).m := fun b => by
      rw [(hW b).m, Zm]; unfold putH
      exact W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (W32 b _ _ _ (Wrote.refl_q809l _ _)
        (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide)
    have cdW : ∀ b, Code (W b).m := fun b =>
      code_wrote_q809l (cdY b) (w5 b) (HS_rw bb (rwY b))
    have x2W : ∀ b, (W b).r 2#5 = 0#64 := fun b => by
      rw [(hW b).keep 2#5 (Or.inr rfl)]; exact (S1 b).2.2.2.2.2.1
    -- b.hi (not taken), cbz (taken)
    refine kpure_q809l hR W 0x10064d4#64 0x10064d8#64 0x54d4
      (.bCond .HI 0xfffffffffffffee8#64) (by decide +kernel) cdW (hra _ (by decide))
      (fun b => ex_bcond_q809l (E b) (W b) _ _ _ .HI false (by
          rw [(hW b).ps, (S1 b).2.2.2.2.2.1]; decide) (by decide)) ?_
    refine kpure_q809l hR W 0x10064d8#64 0x100657c#64 0x54d8
      (.cbz .W64 false (.gpr 2#5) 0xa4#64) (by decide +kernel) cdW (hra _ (by decide))
      (fun b => (ex_cbz (E b) (W b) _ _ 2#5 (by decide) (x2W b)).trans (congrArg (mk (E b) (W b))
        (show (0x10064d8#64 + 0xa4#64 : BitVec 64) = 0x100657c#64 by decide))) ?_
    -- the saved registers
    have Wsp : ∀ b, (W b).sp = T := fun b => by
      rw [(hW b).sp, (S1 b).2.2.2.2.2.2.2.2.1]; exact (hY b).1
    have wW : ∀ b, Wrote (fun x => HS B x ∨ InRange T 16 x) (M2 b) (W b).m := fun b =>
      ((hY b).2.2.2.1.mono (fun x hx => Or.inr hx)).trans_q809l ((w5 b).mono (fun x hx => Or.inl hx))
    have wS : ∀ b, Wrote (fun x => HS B x ∨ Stk S x) (V b).m (W b).m := fun b =>
      ((wY b).mono (fun x hx => Or.inr hx)).trans_q809l ((w5 b).mono (fun x hx => Or.inl hx))
    have saved : ∀ b c, 16 ≤ c → c + 8 ≤ 48 → (W b).m.read64 (at_ T c) = (M2 b).read64 (at_ T c) := by
      intro b c c1 c2
      refine read64_congr_q809l (P := fun x => ¬ (HS B x ∨ InRange T 16 x))
        (fun x hx => (wW b).rd x hx) _ (fun i hi => ?_)
      rw [at_add_q809l]
      rintro (h' | h')
      · have hs : Stk S (at_ T (c + i)) := by
          have := inStk c 8 c2 i hi; rwa [at_add_q809l] at this
        have hs' := h'
        unfold HS InRange at hs'
        rw [toNat_at B 36 (by omega)] at hs'
        have e : at_ T (c + i) = at_ B ((at_ T (c + i)).toNat - B.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have := (at_ T (c + i)).isLt
          rw [toNat_at B _ (by omega)]; omega
        rw [e] at hs
        exact (hV b).sB _ (by omega) hs
      · unfold InRange at h'
        rw [toNat_at T _ (by omega)] at h'
        omega
    have apT : ∀ o o' : Nat, o + 8 ≤ o' ∨ o' + 8 ≤ o → o < 48 → o' < 48 →
        Apart (at_ T o) 8 (at_ T o') 8 := fun o o' h h1 h2 =>
      ap_q809l T o 8 o' 8 h (by omega) (by omega)
    have m2_32 : ∀ b, (M2 b).read64 (at_ T 32) = (V b).r 20#5 := fun b => by
      rw [hM2, hM1]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 32 24 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 32 16 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 32 40 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have m2_40 : ∀ b, (M2 b).read64 (at_ T 40) = (V b).r 19#5 := fun b => by
      rw [hM2, hM1]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 40 24 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 40 16 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have m2_16 : ∀ b, (M2 b).read64 (at_ T 16) = (V b).r 29#5 := fun b => by
      rw [hM2]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 16 24 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have m2_24 : ∀ b, (M2 b).read64 (at_ T 24) = ret := fun b => by
      rw [hM2]; simp only [e8]
      rw [read64_write64_same_q809l]
    have rdW : ∀ b c, 16 ≤ c → c + 8 ≤ 48 → (W b).m.canRead (at_ T c) 8 = true := fun b c c1 c2 =>
      canRead_rw_q809l ((wS b).rwN_q809l (sub b c 8 c2))
    refine kldpX_sp_q809l hR 0x100657c#64 0x1006580#64 0x557c 20#5 19#5 32#64 (at_ T 32)
      (fun b => (V b).r 20#5) (fun b => (V b).r 19#5) (by decide +kernel) cdW (hra _ (by decide))
      rfl rfl (fun b => by rw [Wsp]; exact al) (fun b => by rw [Wsp]; rfl)
      (fun b => rdW b 32 (by omega) (by omega))
      (fun b => by rw [e8]; exact rdW b 40 (by omega) (by omega))
      (fun b => (saved b 32 (by omega) (by omega)).trans (m2_32 b))
      (fun b => by rw [e8]; exact (saved b 40 (by omega) (by omega)).trans (m2_40 b)) ?_
    refine kldpX_sp_q809l hR 0x1006580#64 0x1006584#64 0x5580 29#5 30#5 16#64 (at_ T 16)
      (fun b => (V b).r 29#5) (fun _ => ret) (by decide +kernel)
      (fun b => by rw [setR_m, setR_m]; exact cdW b) (hra _ (by decide))
      rfl rfl (fun b => by rw [setR_sp, setR_sp, Wsp]; exact al)
      (fun b => by rw [setR_sp, setR_sp, Wsp]; rfl)
      (fun b => by rw [setR_m, setR_m]; exact rdW b 16 (by omega) (by omega))
      (fun b => by rw [setR_m, setR_m, e8]; exact rdW b 24 (by omega) (by omega))
      (fun b => by rw [setR_m, setR_m]; exact (saved b 16 (by omega) (by omega)).trans (m2_16 b))
      (fun b => by
        rw [setR_m, setR_m, e8]; exact (saved b 24 (by omega) (by omega)).trans (m2_24 b)) ?_
    obtain ⟨W1, hW1⟩ : ∃ W1 : Bool → Vw, W1 = fun b => setR (setR (setR (setR (W b)
        20#5 ((V b).r 20#5)) 19#5 ((V b).r 19#5)) 29#5 ((V b).r 29#5)) 30#5 ret := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (setR (setR (setR (W b)
        20#5 ((V b).r 20#5)) 19#5 ((V b).r 19#5)) 29#5 ((V b).r 29#5)) 30#5 ret) 0x1006584#64)
        = (fun b => mk (E b) (W1 b) 0x1006584#64) from by funext b; rw [hW1]]
    have W1m : ∀ b, (W1 b).m = (W b).m := fun b => by rw [hW1]; rfl
    refine kpure_q809l hR (fun b => setSp (W1 b) S) 0x1006584#64 0x1006588#64 0x5584
      (.addSubImm .W64 .ADD .sp .sp 0x030#12 false) (by decide +kernel)
      (fun b => by rw [W1m]; exact cdW b) (hra _ (by decide))
      (fun b => by
        rw [ex_addsp, show (W1 b).sp = T by rw [hW1]; exact Wsp b, TS]; rfl) ?_
      (hspf := fun b _ => hSS b)
    refine kpure_q809l hR (fun b => setSp (W1 b) S) 0x1006588#64 ret 0x5588 (.ret (.gpr 30#5))
      (by decide +kernel) (fun b => by rw [setSp_m, W1m]; exact cdW b) (hra _ (by decide))
      (fun b => (ex_ret_q809l (E b) (setSp (W1 b) S) _ 30#5 (by decide)).trans
        (congrArg (mk (E b) _) (show (W1 b).r 30#5 = ret by rw [hW1]; rfl)))
      (cont _ (fun b => ?_))
    have fm : (setSp (W1 b) S).m = (W b).m := W1m b
    obtain ⟨d0, d1, d2, d3, d4⟩ := (hV b).hb
    have mb := mul_bounds (a b).l0 (a b).l1 (a b).l2 (a b).l3 (a b).l4 (r b).l0 (r b).l1 (r b).l2
      (r b).l3 (r b).l4 (aab b).b0 (aab b).b1 (aab b).b2 (aab b).b3 (aab b).b4 (hV b).bm.rb.b0
      (hV b).bm.rb.b1 (hV b).bm.rb.b2 (hV b).bm.rb.b3 (hV b).bm.rb.b4
    refine ⟨mulL (r b) (a b), ⟨fun j hj => ?_, rfl, fun i hi => ?_, fm ▸ wS b, ?_, ?_, ?_, ?_, ?_,
      mulL_HB (hV b).bm.rb (aab b), ?_⟩⟩
    case _ =>
      show (W1 b).r j = (V b).r j
      rw [hW1]
      simp only [setR_r, set]
      by_cases h30 : j = 30#5
      · rw [if_pos h30, h30]; exact (hV b).x30.symm
      rw [if_neg h30]
      by_cases h29 : j = 29#5
      · rw [if_pos h29, h29]
      rw [if_neg h29]
      by_cases h19 : j = 19#5
      · rw [if_pos h19, h19]
      rw [if_neg h19]
      by_cases h20 : j = 20#5
      · rw [if_pos h20, h20]
      rw [if_neg h20]
      have hj' : 19 ≤ j.toNat := hj
      rw [(hW b).keep j (Or.inl hj'), (S1 b).2.2.2.2.2.2.1 j hj', (hY b).2.2.1 j hj' h30]
      exact V4r b j h19 h20 h29
    case _ =>
      show (W1 b).v i = (V b).v i
      rw [show (W1 b).v = (W b).v by rw [hW1]; rfl, (hW b).v, (S1 b).2.2.2.2.2.2.2.2.2]
      exact (hY b).2.1 i hi
    case _ =>
      rw [fm, (hW b).m]; unfold putH
      rw [read32_write32_apart_q809l _ _ _ _ (ap_q809l B 36 4 40 4 (by omega) (by omega) (by omega)),
        read32_write32_same_q809l]; rfl
    case _ =>
      rw [fm, (hW b).m]; unfold putH
      rw [read32_write32_same_q809l]; rfl
    case _ =>
      rw [fm, (hW b).m]; unfold putH
      rw [read32_write32_apart_q809l _ _ _ _ (ap_q809l B 44 4 40 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 44 4 36 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 44 4 52 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 44 4 48 4 (by omega) (by omega) (by omega)),
        read32_write32_same_q809l]; rfl
    case _ =>
      rw [fm, (hW b).m]; unfold putH
      rw [read32_write32_apart_q809l _ _ _ _ (ap_q809l B 48 4 40 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 48 4 36 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 48 4 52 4 (by omega) (by omega) (by omega)),
        read32_write32_same_q809l]; rfl
    case _ =>
      rw [fm, (hW b).m]; unfold putH
      rw [read32_write32_apart_q809l _ _ _ _ (ap_q809l B 52 4 40 4 (by omega) (by omega) (by omega)),
        read32_write32_apart_q809l _ _ _ _ (ap_q809l B 52 4 36 4 (by omega) (by omega) (by omega)),
        read32_write32_same_q809l]; rfl
    case _ =>
      rw [lv_mulL, ha]
      simp only
      rw [lv_addT0 _ _ _ _ _ (tl b 0) (tl b 1) (tl b 2) (tl b 3)]
      have e : leBytesToNum (ChachaPolyCt.readBytes (V b).m (at_ B 56) used ++ [1#8])
          = t b 0 + 2 ^ 32 * t b 1 + 2 ^ 64 * t b 2 + 2 ^ 96 * t b 3 := by
        rw [ht]
        simp only
        rw [← block_val, pad_bytes (Y b).m (V b).m T (at_ B 56) used u2 (hY b).2.2.2.2, le_zeros]
      rw [e]
  have Xw : ∀ b, Wrote (InRange T 16) (M2 b) (X b).m := fun b =>
    (hX b).2.2.2.2.1.mono (fun x hx => by unfold InRange at hx ⊢; omega)
  -- sub x10, x8, #1 ; add x9, sp ; cmp x10, #13 ; mov w10, #1 ; strb w10, [x9, x2] ; b.hi
  have cdX : ∀ b, Code (X b).m := fun b => cdS b _ (wX b _ (Xw b))
  have Xsp : ∀ b, (X b).sp = T := fun b => (hX b).2.2.1
  obtain ⟨X1, hX1⟩ : ∃ X1 : Bool → Vw, X1 = fun b =>
      setR (X b) 10#5 (BitVec.ofNat 64 (used - 1)) := ⟨_, rfl⟩
  refine kpure_q809l hR X1 0x10064f8#64 0x10064fc#64 0x54f8
    (.addSubImm .W64 .SUB (.gpr 10#5) (.gpr 8#5) 0x001#12 false) (by decide +kernel) cdX
    (hra _ (by decide))
    (fun b => by
      have x := ex_subi64 (E b) (X b) 0x10064f8#64 0x10064fc#64 10#5 8#5 rfl rfl (by decide)
        0x001#12
      rw [x, hX1]
      simp only [(hX b).1]
      have e : BitVec.ofNat 64 used - BitVec.zeroExtend 64 (0x001#12)
          = BitVec.ofNat 64 (used - 1) := by
        rw [show BitVec.zeroExtend 64 (0x001#12) = BitVec.ofNat 64 1 from by decide,
          show used = (used - 1) + 1 by omega, BitVec.ofNat_add, Nat.add_sub_cancel]
        exact BitVec.add_sub_cancel _ _
      rw [e]) ?_
  obtain ⟨X2, hX2⟩ : ∃ X2 : Bool → Vw, X2 = fun b => setR (X1 b) 9#5 T := ⟨_, rfl⟩
  refine kpure_q809l hR X2 0x10064fc#64 0x1006500#64 0x54fc
    (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x000#12 false) (by decide +kernel)
    (fun b => by rw [hX1]; exact cdX b) (hra _ (by decide))
    (fun b => by
      rw [ex_addsp0, hX2, show (X1 b).sp = T by rw [hX1]; exact Xsp b]; rfl) ?_
  obtain ⟨X3, hX3⟩ : ∃ X3 : Bool → Vw, X3 = fun b =>
      setPs (X2 b) (cmpf (BitVec.ofNat 64 (used - 1)) (BitVec.ofNat 64 13)) := ⟨_, rfl⟩
  refine kpure_q809l hR X3 0x1006500#64 0x1006504#64 0x5500
    (.addSubImm .W64 .SUBS .xzr (.gpr 10#5) 0x00d#12 false) (by decide +kernel)
    (fun b => by rw [hX2, hX1]; exact cdX b) (hra _ (by decide))
    (fun b => by
      have x := ex_cmpi_q809l (E b) (X2 b) 0x1006500#64 10#5 0x00d#12 (by decide)
      rw [show (X2 b).r 10#5 = BitVec.ofNat 64 (used - 1) by rw [hX2, hX1]; rfl] at x
      rw [x, hX3]; rfl) ?_
  obtain ⟨X4, hX4⟩ : ∃ X4 : Bool → Vw, X4 = fun b => setR (X3 b) 10#5 1#64 := ⟨_, rfl⟩
  have X3m : ∀ b, (X3 b).m = (X b).m := fun b => by rw [hX3, hX2, hX1]; rfl
  refine kpure_q809l hR X4 0x1006504#64 0x1006508#64 0x5504
    (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0001#16 0) (by decide +kernel)
    (fun b => by rw [X3m]; exact cdX b) (hra _ (by decide))
    (fun b => by
      rw [hX4]
      simp only [execInstPure, execMoveWide]
      exact w32 (E b) (X3 b) 0x1006504#64 0x1006508#64 10#5 _ (by decide) rfl) ?_
  obtain ⟨N, hN⟩ : ∃ N : Bool → Memory, N = fun b => (X b).m.write8 (at_ T used) 1#8 := ⟨_, rfl⟩
  have X4m : ∀ b, (X4 b).m = (X b).m := fun b => by rw [hX4]; exact X3m b
  have rwU : ∀ b, RwN (X b).m (at_ T used) 1 := fun b =>
    rwT b _ (Xw b) used 1 (by omega)
  have wN : ∀ b, Wrote (InRange T 16) (M2 b) (N b) := fun b => by
    rw [hN]
    refine (hX b).2.2.2.2.1.mono (B := InRange T 16) (fun x hx => ?_) |>.trans_q809l
      (Wrote.w8 _ (inRange_add T 16 used (by omega) (by omega)) ?_)
    · unfold InRange at hx ⊢; omega
    · have := rwU b 0 (by omega)
      rwa [BitVec.add_zero] at this
  have rdN : ∀ b j, j < 16 → j ≤ used → (N b).read8 (at_ T j)
      = if j < used then (V b).m.read8 (at_ (at_ B 56) j) else if j = used then 1#8 else 0#8 :=
    fun b j hj hju => by
      rw [hN]
      show ((X b).m.write8 (at_ T used) 1#8).read8 (at_ T j) = _
      rw [read8_write8]
      by_cases c : j = used
      · subst c; rw [if_pos rfl, if_neg (by omega), if_pos rfl]
      · rw [if_neg (fun he => c ((at_eq_at (by omega) (by omega)).mp he)), if_pos (by omega)]
        exact (hX b).2.2.2.2.2 j (by omega)
  refine kstrbR hR 0x1006508#64 0x100650c#64 0x5508 10#5 9#5 2#5 (at_ T used) (fun _ => 1#8) N
    (by decide +kernel) (fun b => by rw [X4m]; exact cdX b) (hra _ (by decide)) rfl rfl rfl
    (fun b => by
      rw [show (X4 b).r 9#5 = T by rw [hX4, hX3, hX2]; rfl,
        show (X4 b).r 2#5 = BitVec.ofNat 64 used by rw [hX4, hX3, hX2, hX1]; exact x2X b]
      rfl)
    (fun b => by rw [show (X4 b).r 10#5 = 1#64 by rw [hX4]; rfl]; rfl)
    (fun b => by rw [X4m]; exact rwU b) (fun b => by rw [X4m, hN]) ?_
  obtain ⟨X5, hX5⟩ : ∃ X5 : Bool → Vw, X5 = fun b => setM (X4 b) (N b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (X4 b) (N b)) 0x100650c#64)
      = (fun b => mk (E b) (X5 b) 0x100650c#64) from by funext b; rw [hX5]]
  have X5m : ∀ b, (X5 b).m = N b := fun b => by rw [hX5]; rfl
  have X5r : ∀ b (j : BitVec 5), j ≠ 9#5 → j ≠ 10#5 → (X5 b).r j = (X b).r j := fun b j h9 h10 => by
    rw [hX5, hX4, hX3, hX2, hX1]; simp only [setM_r, setR_r, setPs_r, set, if_neg h9, if_neg h10]
  have X5sp : ∀ b, (X5 b).sp = T := fun b => by rw [hX5, hX4, hX3, hX2, hX1]; exact Xsp b
  have X5v : ∀ b, (X5 b).v = (V b).v := fun b => by
    rw [hX5, hX4, hX3, hX2, hX1]; exact (hX b).2.2.2.1
  have X5x9 : ∀ b, (X5 b).r 9#5 = T := fun b => by rw [hX5, hX4, hX3, hX2]; rfl
  have X5x10 : ∀ b, (X5 b).r 10#5 = 1#64 := fun b => by rw [hX5, hX4]; rfl
  have X5x2 : ∀ b, (X5 b).r 2#5 = BitVec.ofNat 64 used := fun b => by
    rw [X5r b _ (by decide) (by decide)]; exact x2X b
  have hiv : ∀ b, ConditionHolds .HI (X5 b).ps = decide (13 < used - 1) := fun b => by
    rw [show (X5 b).ps = cmpf (BitVec.ofNat 64 (used - 1)) (BitVec.ofNat 64 13) by
      rw [hX5, hX4, hX3]; rfl]
    show ((cmpf _ _).c && !(cmpf _ _).z) = _
    rw [cmpf_c_q809l, cmpf_z, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show used - 1 < 2 ^ 64 by omega)]
    have e : (BitVec.ofNat 64 (used - 1) = BitVec.ofNat 64 13) ↔ used - 1 = 13 := by
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h]
    simp only [e, show 13 % 2 ^ 64 = 13 from rfl]
    by_cases c : 13 < used - 1
    · rw [decide_eq_true c, decide_eq_true (show 13 ≤ used - 1 by omega),
        decide_eq_false (show ¬ used - 1 = 13 by omega)]; rfl
    · rw [decide_eq_false c]
      by_cases d : 13 ≤ used - 1
      · rw [decide_eq_true d, decide_eq_true (show used - 1 = 13 by omega)]; rfl
      · rw [decide_eq_false d]; rfl
  refine kpure_q809l hR X5 0x100650c#64 (if used = 15 then 0x1006530#64 else 0x1006510#64) 0x550c
    (.bCond .HI 0x24#64) (by decide +kernel)
    (fun b => by rw [X5m]; exact cdS b _ (wX b _ (wN b))) (hra _ (by decide))
    (fun b => ex_bcond_q809l (E b) (X5 b) _ _ _ .HI (decide (13 < used - 1)) (hiv b) (by
      by_cases c : used = 15
      · rw [if_pos c, decide_eq_true (show 13 < used - 1 by omega)]
        decide
      · rw [if_neg c, decide_eq_false (show ¬ 13 < used - 1 by omega)]
        decide)) ?_
  by_cases c15 : used = 15
  · rw [if_pos c15]
    refine rest X5 (fun b => ⟨X5sp b, fun i _ => by rw [X5v], fun j hj h30 => ?_,
      by rw [X5m]; exact wN b, fun j hj => by rw [X5m]; exact rdN b j hj (by omega)⟩)
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [X5r b j (ne _ (by decide)) (ne _ (by decide))]
    exact kX b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
  rw [if_neg c15]
  have u14 : used ≤ 14 := by omega
  have cdN : ∀ b, Code (N b) := fun b => cdS b _ (wX b _ (wN b))
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : Bool → Vw, Y1 = fun b => setR (X5 b) 10#5 14#64 := ⟨_, rfl⟩
  refine kpure_q809l hR Y1 0x1006510#64 0x1006514#64 0x5510
    (.moveWide .W32 .MOVZ (.gpr 10#5) 0x000e#16 0) (by decide +kernel)
    (fun b => by rw [X5m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      rw [hY1]
      simp only [execInstPure, execMoveWide]
      exact w32 (E b) (X5 b) 0x1006510#64 0x1006514#64 10#5 _ (by decide) rfl) ?_
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : Bool → Vw, Y2 = fun b => setR (Y1 b) 8#5 (at_ T used) := ⟨_, rfl⟩
  refine kpure_q809l hR Y2 0x1006514#64 0x1006518#64 0x5514
    (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [hY1, setR_m, X5m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      have x := ex_add64 (E b) (Y1 b) 0x1006514#64 0x1006518#64 8#5 9#5 8#5 rfl rfl (by decide)
        (by decide)
      rw [x, hY2, show (Y1 b).r 9#5 = T by rw [hY1]; exact X5x9 b,
        show (Y1 b).r 8#5 = BitVec.ofNat 64 used by
          rw [hY1]
          simp (config := { decide := true }) only [setR_r, set, if_false]
          rw [X5r b _ (by decide) (by decide)]; exact (hX b).1]
      rfl) ?_
  obtain ⟨Y3, hY3⟩ : ∃ Y3 : Bool → Vw, Y3 = fun b => setR (Y2 b) 1#5 0#64 := ⟨_, rfl⟩
  have Y2m : ∀ b, (Y2 b).m = N b := fun b => by rw [hY2, hY1]; exact X5m b
  refine kpure_q809l hR Y3 0x1006518#64 0x100651c#64 0x5518
    (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) (by decide +kernel)
    (fun b => by rw [Y2m]; exact cdN b) (hra _ (by decide))
    (fun b => by rw [hY3]; exact ex_movw1 (E b) (Y2 b) _) ?_
  obtain ⟨Y4, hY4⟩ : ∃ Y4 : Bool → Vw, Y4 = fun b => setPs (setR (Y3 b) 10#5
      (BitVec.ofNat 64 (14 - used))) (cmpf 14#64 (BitVec.ofNat 64 used)) := ⟨_, rfl⟩
  have Y3m : ∀ b, (Y3 b).m = N b := fun b => by rw [hY3]; exact Y2m b
  have sub14 : (14#64 : BitVec 64) - BitVec.ofNat 64 used = BitVec.ofNat 64 (14 - used) := by
    rw [show (14#64 : BitVec 64) = BitVec.ofNat 64 (14 - used) + BitVec.ofNat 64 used by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel u14]]
    exact BitVec.add_sub_cancel _ _
  refine kpure_q809l hR Y4 0x100651c#64 0x1006520#64 0x551c
    (.addSubShift .W64 .SUBS (.gpr 10#5) (.gpr 10#5) (.gpr 2#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [Y3m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      rw [ex_subsr, hY4, show (Y3 b).r 10#5 = 14#64 by rw [hY3, hY2, hY1]; rfl,
        show (Y3 b).r 2#5 = BitVec.ofNat 64 used by
          rw [hY3, hY2, hY1]; exact X5x2 b, sub14]
      rfl) ?_
  obtain ⟨Y5, hY5⟩ : ∃ Y5 : Bool → Vw, Y5 = fun b => setR (Y4 b) 0#5 (at_ T (used + 1)) := ⟨_, rfl⟩
  have Y4m : ∀ b, (Y4 b).m = N b := fun b => by rw [hY4]; exact Y3m b
  refine kpure_q809l hR Y5 0x1006520#64 0x1006524#64 0x5520
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x001#12 false) (by decide +kernel)
    (fun b => by rw [Y4m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      have x := ex_addi64 (E b) (Y4 b) 0x1006520#64 0x1006524#64 0#5 8#5 rfl rfl (by decide)
        0x001#12
      rw [x, hY5, show (Y4 b).r 8#5 = at_ T used by rw [hY4, hY3, hY2]; rfl,
        show BitVec.zeroExtend 64 (0x001#12) = BitVec.ofNat 64 1 from by decide, at_add_q809l]) ?_
  obtain ⟨Y6, hY6⟩ : ∃ Y6 : Bool → Vw, Y6 = fun b => setR (Y5 b) 9#5 (BitVec.ofNat 64 (14 - used)) :=
    ⟨_, rfl⟩
  have Y5m : ∀ b, (Y5 b).m = N b := fun b => by rw [hY5]; exact Y4m b
  refine kpure_q809l hR Y6 0x1006524#64 0x1006528#64 0x5524
    (.condSelect .W64 .CSEL (.gpr 9#5) .xzr (.gpr 10#5) .CC) (by decide +kernel)
    (fun b => by rw [Y5m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      have cc : ConditionHolds .CC (Y5 b).ps = false := by
        rw [show (Y5 b).ps = cmpf 14#64 (BitVec.ofNat 64 used) by rw [hY5, hY4]; rfl]
        show (!(cmpf _ _).c) = false
        rw [cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show used < 2 ^ 64 by omega),
          decide_eq_true (show used ≤ (14#64 : BitVec 64).toNat from u14)]
        rfl
      rw [ex_cselz _ _ _ cc, hY6, show (Y5 b).r 10#5 = BitVec.ofNat 64 (14 - used) by
        rw [hY5, hY4]; rfl]
      exact congrArg (mk (E b) _) (show (0x1006524#64 + 4#64 : BitVec 64) = 0x1006528#64
        by decide)) ?_
  obtain ⟨Y7, hY7⟩ : ∃ Y7 : Bool → Vw, Y7 = fun b => setR (Y6 b) 2#5 (BitVec.ofNat 64 (15 - used)) :=
    ⟨_, rfl⟩
  have Y6m : ∀ b, (Y6 b).m = N b := fun b => by rw [hY6]; exact Y5m b
  refine kpure_q809l hR Y7 0x1006528#64 0x100652c#64 0x5528
    (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 9#5) 0x001#12 false) (by decide +kernel)
    (fun b => by rw [Y6m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      have x := ex_addi64 (E b) (Y6 b) 0x1006528#64 0x100652c#64 2#5 9#5 rfl rfl (by decide)
        0x001#12
      rw [x, hY7, show (Y6 b).r 9#5 = BitVec.ofNat 64 (14 - used) by rw [hY6]; rfl,
        show BitVec.zeroExtend 64 (0x001#12) = BitVec.ofNat 64 1 from by decide,
        ← BitVec.ofNat_add, show 14 - used + 1 = 15 - used by omega]) ?_
  obtain ⟨Y8, hY8⟩ : ∃ Y8 : Bool → Vw, Y8 = fun b => setR (Y7 b) 30#5 0x1006530#64 := ⟨_, rfl⟩
  have Y7m : ∀ b, (Y7 b).m = N b := fun b => by rw [hY7]; exact Y6m b
  refine kpure_q809l hR Y8 0x100652c#64 0x100d800#64 0x552c (.bl 0x72d4#64) (by decide +kernel)
    (fun b => by rw [Y7m]; exact cdN b) (hra _ (by decide))
    (fun b => by
      rw [ex_bl, hY8]
      exact congrArg (mk (E b) _) (show (0x100652c#64 + 0x72d4#64 : BitVec 64) = 0x100d800#64
        by decide)) ?_
  have Y8m : ∀ b, (Y8 b).m = N b := fun b => by rw [hY8]; exact Y7m b
  have Dn : (at_ T (used + 1)).toNat = T.toNat + (used + 1) := toNat_at T _ (by omega)
  refine memsetZ hR (at_ T (used + 1)) 0x1006530#64 (15 - used) (by omega) (by omega) Y8
    (fun b => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) hra (fun Z hZ => ?_)
  · rw [hY8, hY7, hY6, hY5]; rfl
  · rw [hY8, hY7, hY6, hY5, hY4, hY3]; rfl
  · rw [hY8, hY7]; rfl
  · rw [hY8]; rfl
  · rw [Y8m]
    refine (wX b _ (wN b)).rwN_q809l (fun i hi => ?_)
    rw [at_add_q809l]
    have := sub b (used + 1 + i) 1 (by omega) 0 (by omega)
    rwa [BitVec.add_zero] at this
  · rw [Y8m]; exact cdN b
  · omega
  have Zw : ∀ b, Wrote (InRange T 16) (M2 b) (Z b).m := fun b => by
    have w := (hZ b).wr
    rw [Y8m] at w
    refine (wN b).trans_q809l (w.mono (fun x hx => ?_))
    unfold InRange at hx ⊢
    rw [Dn] at hx
    omega
  have Zr : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 4#5 → j ≠ 8#5 → j ≠ 9#5 →
      j ≠ 10#5 → j ≠ 30#5 → (Z b).r j = (X b).r j := fun b j h0 h1 h2 h4 h8 h9 h10 h30 => by
    rw [(hZ b).keep j h1 h4, hY8, hY7, hY6, hY5, hY4, hY3, hY2, hY1]
    simp only [setR_r, setPs_r, set, if_neg h0, if_neg h1, if_neg h2, if_neg h8, if_neg h9,
      if_neg h10, if_neg h30]
    exact X5r b j h9 h10
  refine rest Z (fun b => ⟨?_, fun i hi => ?_, fun j hj h30 => ?_, Zw b, fun j hj => ?_⟩)
  · rw [(hZ b).sp, hY8, hY7, hY6, hY5, hY4, hY3, hY2, hY1]; exact X5sp b
  · rw [(hZ b).v i hi, hY8, hY7, hY6, hY5, hY4, hY3, hY2, hY1]
    exact congrFun (X5v b) i
  · have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [Zr b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
      (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) h30]
    exact kX b j (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))
  · by_cases c : j ≤ used
    · have w := (hZ b).wr
      rw [Y8m] at w
      rw [w.rd (at_ T j) (fun h => by
        unfold InRange at h
        rw [Dn, toNat_at T j (by omega)] at h
        omega)]
      exact rdN b j hj c
    · have z := (hZ b).zero (j - (used + 1)) (by omega)
      rw [show at_ (at_ T (used + 1)) (j - (used + 1)) = at_ T (used + 1 + (j - (used + 1)))
        from at_add_q809l T _ _, show used + 1 + (j - (used + 1)) = j by omega] at z
      rw [z, if_neg (by omega), if_neg (by omega)]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpd3
/-!
# q772 Poly1305: all of `CRYPTO_poly1305_update`, on memory
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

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

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyUpdC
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

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFin
/-!
# q772 Poly1305: `CRYPTO_poly1305_finish`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_x29z (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) (mk E V pc)
      = mk E (setR V 29#5 V.sp) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  have z : (BitVec.zeroExtend 64 (0x000#12) : BitVec 64) = 0#64 := by decide
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64, z,
    BitVec.add_zero]
  exact w64 E V pc (pc + 4#64) 29#5 _ (by decide) rfl

set_option maxHeartbeats 8000000 in
theorem finExec {E : Bool → State} (hR : Run E s₀) (q B X S ret : BitVec 64) (u : Nat)
    (r h : Bool → L5) (V : Bool → Vw) (hV : ∀ b, FinIn (V b) B X S ret q u (r b) (h b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, ∃ h', lastH (V b).m B u (r b) (h b) h' ∧
        FinOut (V b) (W b) B X S (tagNum h' ((V b).m.read32 (at_ B 80))
          ((V b).m.read32 (at_ B 84)) ((V b).m.read32 (at_ B 88))
          ((V b).m.read32 (at_ B 92)))) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100658c#64) Q := by
  suffices key : (∀ b, S.toNat ≤ (s₀ b).sp.toNat) →
      Reach k s₀ (fun b => mk (E b) (V b) 0x100658c#64) Q by
    intro h0
    exact key (fun b => by have := h0 b; rw [show (mk (E b) (V b) 0x100658c#64).sp = S from (hV b).sp] at this; exact this) h0
  intro hSS
  have bb : B.toNat + 96 < 2 ^ 64 := (hV false).bm.bnd
  have lo : 80 ≤ S.toNat := (hV false).lo
  have xx : X.toNat + 16 ≤ 2 ^ 64 := (hV false).xx
  have ult : u < 16 := (hV false).ult
  have Sl := S.isLt
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = S - 32#64 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : BitVec 64, U = S - 80#64 := ⟨_, rfl⟩
  have Tn : T.toNat = S.toNat - 32 := by
    rw [hT, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have Un : U.toNat = S.toNat - 80 := by
    rw [hU, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using lo))]; rfl
  have al : (T &&& 0b1111#64) = 0#64 := by
    have h1 := (hV false).al
    rw [align_iff] at h1
    rw [align_iff, Tn]; omega
  have TS : T + 32#64 = S := by rw [hT]; exact BitVec.sub_add_cancel _ _
  have UT : T = at_ U 48 := by
    apply BitVec.eq_of_toNat_eq
    show _ = (U + BitVec.ofNat 64 48).toNat
    rw [toNat_add_of_q809l U _ (by omega)]; omega
  have T48 : T - 0x30#64 = U := by rw [UT]; exact BitVec.add_sub_cancel _ _
  have stk : ∀ b, RwN (V b).m U 80 := fun b => by rw [hU]; exact (hV b).stk
  have UU : ∀ n, at_ T n = at_ U (48 + n) := fun n => by rw [UT]; exact at_add_q809l U 48 n
  have stkT : ∀ b c n, c + n ≤ 32 → RwN (V b).m (at_ T c) n := fun b c n hc i hi => by
    rw [at_add_q809l, UU]; exact stk b _ (by omega)
  have inS : ∀ c n, c + n ≤ 32 → InSet (FS B X S) (at_ T c) n := fun c n hc i hi => by
    right; right
    rw [← hU, at_add_q809l, UU]
    exact inRange_add U 80 _ (by omega) (by omega)
  have rwA : ∀ b x, FS B X S x → IsRw (V b).m x := fun b x hx => by
    rcases hx with hx | hx | hx
    · obtain ⟨j, hj, e⟩ := inR_inv_q809l B x bb 36 20 (by omega) hx
      rw [e]
      have := (hV b).rwB (36 + j) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this
    · unfold InRange at hx
      have e : x = at_ X (x.toNat - X.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        show _ = (X + BitVec.ofNat 64 _).toNat
        rw [toNat_add_of_q809l X _ (by omega)]; omega
      have := (hV b).rwX (x.toNat - X.toNat) (by omega)
      rw [at_add_q809l, Nat.zero_add] at this
      rwa [← e] at this
    · rw [← hU] at hx
      unfold InRange at hx
      have e : x = at_ U (x.toNat - U.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        show _ = (U + BitVec.ofNat 64 _).toNat
        rw [toNat_add_of_q809l U _ (by omega)]; omega
      have := stk b (x.toNat - U.toNat) (by omega)
      rwa [show U + BitVec.ofNat 64 (x.toNat - U.toNat) = at_ U (x.toNat - U.toNat) from rfl,
        ← e] at this
  have cdW : ∀ b (m : Memory), Wrote (FS B X S) (V b).m m → Code m := fun b m w =>
    code_wrote_q809l (hV b).bm.code w (rwA b)
  have cd0 : ∀ b, Code (V b).m := fun b => (hV b).bm.code
  have e8 : ∀ c : Nat, at_ T c + 8#64 = at_ T (c + 8) := fun c => at_add_q809l T c 8
  have az : at_ T 0 = T := BitVec.add_zero _
  -- stp x29, x30, [sp, #-32]!
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b =>
      ((V b).m.write64 (at_ T 0) ((V b).r 29#5)).write64 (at_ T 0 + 8#64) ret := ⟨_, rfl⟩
  have w1 : ∀ b, Wrote (FS B X S) (V b).m (M1 b) := fun b => by
    rw [hM1]; simp only [e8]
    refine (Wrote.w64_q809l _ (inS 0 8 (by omega)) (stkT b 0 8 (by omega))).trans_q809l
      (Wrote.w64_q809l _ (inS 8 8 (by omega)) ?_)
    exact rwN_write64_q809l _ _ (stkT b 8 8 (by omega))
  refine kstpPre hR 0x100658c#64 0x1006590#64 0x558c 29#5 30#5 0xffffffffffffffe0#64 T
    (fun b => (V b).r 29#5) (fun _ => ret) M1 (by decide +kernel) cd0 (hra _ (by decide))
    rfl rfl (fun b => by rw [(hV b).sp]; exact (hV b).al)
    (fun b => by
      rw [(hV b).sp, hT, show (0xffffffffffffffe0#64 : BitVec 64) = -(32#64) by decide,
        ← BitVec.sub_eq_add_neg])
    (fun _ => rfl) (fun b => (hV b).x30)
    (fun b => by rw [← az]; exact stkT b 0 8 (by omega))
    (fun b => by rw [← az, e8]; exact stkT b 8 8 (by omega))
    (fun b => by rw [hM1, az]) ?_ (hspf := fun b _ => by rw [Tn]; have := hSS b; omega)
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setSp (setM (V b) (M1 b)) T := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setSp (setM (V b) (M1 b)) T) 0x1006590#64)
      = (fun b => mk (E b) (V1 b) 0x1006590#64) from by funext b; rw [hV1]]
  have V1m : ∀ b, (V1 b).m = M1 b := fun b => by rw [hV1]; rfl
  have V1r : ∀ b j, (V1 b).r j = (V b).r j := fun b j => by rw [hV1]; rfl
  have V1sp : ∀ b, (V1 b).sp = T := fun b => by rw [hV1]; rfl
  -- neg w8, w0
  obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => setR (V1 b) 8#5 (zx (0#32 - lo32 q)) :=
    ⟨_, rfl⟩
  refine kpure_q809l hR V2 0x1006590#64 0x1006594#64 0x5590
    (.addSubShift .W32 .SUB (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [V1m]; exact cdW b _ (w1 b)) (hra _ (by decide))
    (fun b => by
      have x := ex_neg32 (E b) (V1 b) 0x1006590#64 0x1006594#64 8#5 0#5 rfl rfl (by decide)
      rw [x, hV2, V1r, (hV b).x0]) ?_
  have V2m : ∀ b, (V2 b).m = M1 b := fun b => by rw [hV2]; exact V1m b
  have V2sp : ∀ b, (V2 b).sp = T := fun b => by rw [hV2]; exact V1sp b
  have V2r : ∀ b (j : BitVec 5), j ≠ 8#5 → (V2 b).r j = (V b).r j := fun b j hj => by
    rw [hV2]; simp only [setR_r, set, if_neg hj, V1r]
  -- stp x20, x19, [sp, #16]
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b =>
      ((M1 b).write64 (at_ T 16) ((V b).r 20#5)).write64 (at_ T 16 + 8#64) ((V b).r 19#5) := ⟨_, rfl⟩
  have w2 : ∀ b, Wrote (FS B X S) (V b).m (M2 b) := fun b => by
    rw [hM2]; simp only [e8]
    refine (w1 b).trans_q809l ((Wrote.w64_q809l _ (inS 16 8 (by omega))
      ((w1 b).rwN_q809l (stkT b 16 8 (by omega)))).trans_q809l (Wrote.w64_q809l _ (inS 24 8 (by omega)) ?_))
    exact rwN_write64_q809l _ _ ((w1 b).rwN_q809l (stkT b 24 8 (by omega)))
  refine kstpX_sp hR 0x1006594#64 0x1006598#64 0x5594 20#5 19#5 16#64 (at_ T 16)
    (fun b => (V b).r 20#5) (fun b => (V b).r 19#5) M2 (by decide +kernel)
    (fun b => by rw [V2m]; exact cdW b _ (w1 b)) (hra _ (by decide)) rfl rfl
    (fun b => by rw [V2sp]; exact al) (fun b => by rw [V2sp]; rfl)
    (fun b => V2r b _ (by decide)) (fun b => V2r b _ (by decide))
    (fun b => by rw [V2m]; exact (w1 b).rwN_q809l (stkT b 16 8 (by omega)))
    (fun b => by rw [V2m, e8]; exact (w1 b).rwN_q809l (stkT b 24 8 (by omega)))
    (fun b => by rw [hM2, V2m]) ?_
  obtain ⟨V3, hV3⟩ : ∃ V3 : Bool → Vw, V3 = fun b => setR (setM (V2 b) (M2 b)) 19#5 X := ⟨_, rfl⟩
  refine kpure_q809l hR V3 0x1006598#64 0x100659c#64 0x5598
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 1#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [setM_m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV3]
      simp only [setM_r, V2r b _ (show (1#5 : BitVec 5) ≠ 8#5 by decide), (hV b).x1]; rfl) ?_
  have V3m : ∀ b, (V3 b).m = M2 b := fun b => by rw [hV3]; rfl
  have V3sp : ∀ b, (V3 b).sp = T := fun b => by rw [hV3]; exact V2sp b
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = zx (0#32 - lo32 q) &&& 0x000000000000003f#64 := ⟨_, rfl⟩
  have qo : q + o = B := by rw [ho, x21_val]; exact (hV false).qB
  obtain ⟨V4, hV4⟩ : ∃ V4 : Bool → Vw, V4 = fun b => setR (V3 b) 8#5 o := ⟨_, rfl⟩
  refine kpure_q809l hR V4 0x100659c#64 0x10065a0#64 0x559c
    (.logicalImm .W64 .AND (.gpr 8#5) (.gpr 8#5) 0x000000000000003f#64) (by decide +kernel)
    (fun b => by rw [V3m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      have x := ex_andi64 (E b) (V3 b) 0x100659c#64 0x10065a0#64 8#5 8#5 rfl rfl (by decide)
        0x000000000000003f#64
      have e : (V3 b).r 8#5 = zx (0#32 - lo32 q) := by rw [hV3, hV2]; rfl
      rw [x, hV4, e, ho]) ?_
  obtain ⟨V5, hV5⟩ : ∃ V5 : Bool → Vw, V5 = fun b => setR (V4 b) 29#5 T := ⟨_, rfl⟩
  have V4m : ∀ b, (V4 b).m = M2 b := fun b => by rw [hV4]; exact V3m b
  have V4sp : ∀ b, (V4 b).sp = T := fun b => by rw [hV4]; exact V3sp b
  refine kpure_q809l hR V5 0x10065a0#64 0x10065a4#64 0x55a0
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) (by decide +kernel)
    (fun b => by rw [V4m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by rw [ex_x29z, hV5, V4sp]; rfl) ?_
  obtain ⟨V6, hV6⟩ : ∃ V6 : Bool → Vw, V6 = fun b => setR (V5 b) 20#5 B := ⟨_, rfl⟩
  have V5m : ∀ b, (V5 b).m = M2 b := fun b => by rw [hV5]; exact V4m b
  refine kpure_q809l hR V6 0x10065a4#64 0x10065a8#64 0x55a4
    (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 0#5) (.gpr 8#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [V5m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      have x := ex_add64 (E b) (V5 b) 0x10065a4#64 0x10065a8#64 20#5 0#5 8#5 rfl rfl (by decide)
        (by decide)
      have e0 : (V5 b).r 0#5 = q := by
        rw [hV5, hV4, hV3]
        simp (config := { decide := true }) only [setR_r, set, if_false, setM_r]
        rw [V2r b _ (by decide)]; exact (hV b).x0
      have e8' : (V5 b).r 8#5 = o := by rw [hV5, hV4]; rfl
      rw [x, hV6, e0, e8', qo]) ?_
  have V6m : ∀ b, (V6 b).m = M2 b := fun b => by rw [hV6]; exact V5m b
  -- reads of the struct are not affected by the frame stores
  have stkA : ∀ b (m : Memory), Wrote (InRange U 80) (V b).m m → ∀ c n, c + n ≤ 96 →
      ∀ i, i < n → ¬ InRange U 80 (at_ B c + BitVec.ofNat 64 i) := fun b m _ c n hc i hi => by
    rw [at_add_q809l, hU]; exact (hV b).bS _ (by omega)
  have wU2 : ∀ b, Wrote (InRange U 80) (V b).m (M2 b) := fun b => by
    have inU : ∀ c n, c + n ≤ 32 → InSet (InRange U 80) (at_ T c) n := fun c n hc i hi => by
      rw [at_add_q809l, UU]
      exact inRange_add U 80 _ (by omega) (by omega)
    have a : Wrote (InRange U 80) (V b).m (M1 b) := by
      rw [hM1]; simp only [e8]
      exact (Wrote.w64_q809l _ (inU 0 8 (by omega)) (stkT b 0 8 (by omega))).trans_q809l
        (Wrote.w64_q809l _ (inU 8 8 (by omega)) (rwN_write64_q809l _ _ (stkT b 8 8 (by omega))))
    rw [hM2]; simp only [e8]
    exact a.trans_q809l ((Wrote.w64_q809l _ (inU 16 8 (by omega)) (a.rwN_q809l (stkT b 16 8 (by omega)))).trans_q809l
      (Wrote.w64_q809l _ (inU 24 8 (by omega)) (rwN_write64_q809l _ _ (a.rwN_q809l (stkT b 24 8 (by omega))))))
  have k32 : ∀ b c, c + 4 ≤ 96 → (M2 b).read32 (at_ B c) = (V b).m.read32 (at_ B c) :=
    fun b c hc => wrote_read32 (wU2 b) _ (stkA b _ (wU2 b) c 4 hc)
  have used2 : ∀ b, (M2 b).read64 (at_ B 72) = BitVec.ofNat 64 u := fun b => by
    rw [← (hV b).used]
    exact read64_congr_q809l (P := fun a => ¬ InRange U 80 a) (fun a ha => (wU2 b).rd a ha) _
      (stkA b _ (wU2 b) 72 8 (by omega))
  obtain ⟨V7, hV7⟩ : ∃ V7 : Bool → Vw, V7 = fun b => setR (V6 b) 2#5 (BitVec.ofNat 64 u) :=
    ⟨_, rfl⟩
  have x20V6 : ∀ b, (V6 b).r 20#5 = B := fun b => by rw [hV6]; rfl
  refine kldrX hR 0x10065a8#64 0x10065ac#64 0x55a8 2#5 20#5 72#64 (at_ B 72)
    (fun _ => BitVec.ofNat 64 u) (by decide +kernel)
    (fun b => by rw [V6m]; exact cdW b _ (w2 b)) (hra _ (by decide)) rfl rfl
    (fun b => by rw [x20V6]; rfl)
    (fun b => by
      rw [V6m]
      refine canRead_rw_q809l ((w2 b).rwN_q809l (fun i hi => ?_))
      rw [at_add_q809l]
      have := (hV b).rwB (72 + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this)
    (fun b => by rw [V6m]; exact used2 b) ?_
  rw [show (fun b => mk (E b) (setR (V6 b) 2#5 (BitVec.ofNat 64 u)) 0x10065ac#64)
      = (fun b => mk (E b) (V7 b) 0x10065ac#64) from by funext b; rw [hV7]]
  have V7m : ∀ b, (V7 b).m = M2 b := fun b => by rw [hV7]; exact V6m b
  have V7sp : ∀ b, (V7 b).sp = T := fun b => by rw [hV7, hV6, hV5]; exact V4sp b
  have V7v : ∀ b, (V7 b).v = (V b).v := fun b => by rw [hV7, hV6, hV5, hV4, hV3, hV2, hV1]; rfl
  have V7x19 : ∀ b, (V7 b).r 19#5 = X := fun b => by rw [hV7, hV6, hV5, hV4, hV3]; rfl
  have V7x20 : ∀ b, (V7 b).r 20#5 = B := fun b => by rw [hV7, hV6]; rfl
  have V7x2 : ∀ b, (V7 b).r 2#5 = BitVec.ofNat 64 u := fun b => by rw [hV7]; rfl
  have V7k : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → (V7 b).r j = (V b).r j :=
    fun b j hj h29 => by
      have ne : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := fun c hc e => by rw [e] at hj; omega
      rw [hV7, hV6, hV5, hV4, hV3]
      simp only [setR_r, set, setM_r, if_neg h29, if_neg (ne 2#5 (by decide)),
        if_neg (ne 20#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 19#5 (by decide))]
      exact V2r b j (ne _ (by decide))
  -- the join at the final reduction
  have join : ∀ (Y : Bool → Vw) (h' : Bool → L5), (∀ b, (Y b).r 19#5 = X ∧ (Y b).r 20#5 = B ∧
        (∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → (Y b).r j = (V b).r j) ∧
        (Y b).sp = T ∧ (∀ i : BitVec 5, i ≠ 0#5 → (Y b).v i = (V b).v i) ∧
        Wrote (fun x => HS B x ∨ InRange U 48 x) (M2 b) (Y b).m ∧
        (Y b).m.read32 (at_ B 36) = BitVec.ofNat 32 (h' b).l0 ∧
        (Y b).m.read32 (at_ B 40) = BitVec.ofNat 32 (h' b).l1 ∧
        (Y b).m.read32 (at_ B 44) = BitVec.ofNat 32 (h' b).l2 ∧
        (Y b).m.read32 (at_ B 48) = BitVec.ofNat 32 (h' b).l3 ∧
        (Y b).m.read32 (at_ B 52) = BitVec.ofNat 32 (h' b).l4 ∧
        HB (h' b) ∧ lastH (V b).m B u (r b) (h b) (h' b)) →
      Reach k s₀ (fun b => mk (E b) (Y b) 0x10065bc#64) Q := by
    intro Y h' hY
    have w3 : ∀ b, Wrote (FS B X S) (V b).m (Y b).m := fun b => by
      refine (w2 b).trans_q809l ((hY b).2.2.2.2.2.1.mono (fun x hx => ?_))
      rcases hx with hx | hx
      · exact Or.inl hx
      · right; right
        rw [← hU]
        unfold InRange at hx ⊢; omega
    have away : ∀ b x, ¬ InRange (at_ B 36) 20 x → ¬ InRange U 48 x →
        (Y b).m.read8 x = (M2 b).read8 x := fun b x h1 h2 =>
      (hY b).2.2.2.2.2.1.rd x (fun h => h.elim h1 h2)
    have k80 : ∀ b c, 80 ≤ c → c + 4 ≤ 96 → (Y b).m.read32 (at_ B c) = (V b).m.read32 (at_ B c) := by
      intro b c c1 c2
      rw [← k32 b c c2]
      refine wrote_read32 (hY b).2.2.2.2.2.1 _ (fun i hi => ?_)
      rw [at_add_q809l]
      rintro (h1 | h1)
      · unfold HS InRange at h1
        rw [toNat_at B (c + i) (by omega), toNat_at B 36 (by omega)] at h1; omega
      · refine (hV b).bS (c + i) (by omega) ?_
        rw [← hU]
        unfold InRange at h1 ⊢; omega
    have savedY : ∀ b c, c + 8 ≤ 32 → (Y b).m.read64 (at_ T c) = (M2 b).read64 (at_ T c) := by
      intro b c hc
      refine read64_congr_q809l (P := fun x => ¬ (InRange (at_ B 36) 20 x ∨ InRange U 48 x))
        (fun x hx => (hY b).2.2.2.2.2.1.rd x hx) _ (fun i hi => ?_)
      rw [at_add_q809l]
      have tn : (at_ T (c + i)).toNat = T.toNat + (c + i) := toNat_at T _ (by omega)
      rintro (h1 | h1)
      · obtain ⟨j, hj, e⟩ := inR_inv_q809l B _ bb 36 20 (by omega) h1
        refine (hV b).bS (36 + j) (by omega) ?_
        rw [← e, ← hU]
        unfold InRange; omega
      · unfold InRange at h1; omega
    have apT : ∀ o o' : Nat, o + 8 ≤ o' ∨ o' + 8 ≤ o → o < 32 → o' < 32 →
        Apart (at_ T o) 8 (at_ T o') 8 := fun o o' h h1 h2 =>
      ap_q809l T o 8 o' 8 h (by omega) (by omega)
    have s29 : ∀ b, (M2 b).read64 (at_ T 0) = (V b).r 29#5 := fun b => by
      rw [hM2, hM1]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 0 24 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 0 16 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 0 8 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have s30 : ∀ b, (M2 b).read64 (at_ T 8) = ret := fun b => by
      rw [hM2, hM1]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 8 24 (by omega) (by omega) (by omega)),
        read64_write64_apart_q809l _ _ _ _ (apT 8 16 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have s20 : ∀ b, (M2 b).read64 (at_ T 16) = (V b).r 20#5 := fun b => by
      rw [hM2]; simp only [e8]
      rw [read64_write64_apart_q809l _ _ _ _ (apT 16 24 (by omega) (by omega) (by omega)),
        read64_write64_same_q809l]
    have s19 : ∀ b, (M2 b).read64 (at_ T 24) = (V b).r 19#5 := fun b => by
      rw [hM2]; simp only [e8]
      rw [read64_write64_same_q809l]
    have tin : ∀ b, TailIn (Y b) B X T ret ((V b).r 19#5) ((V b).r 20#5) ((V b).r 29#5) (h' b)
        ((V b).m.read32 (at_ B 80)) ((V b).m.read32 (at_ B 84)) ((V b).m.read32 (at_ B 88))
        ((V b).m.read32 (at_ B 92)) := fun b => by
      obtain ⟨y19, y20, -, ysp, -, -, a36, a40, a44, a48, a52, hb', -⟩ := hY b
      have TU : ∀ x, InRange T 32 x → InRange (S - 80#64) 80 x := fun x hx => by
        rw [← hU]; unfold InRange at hx ⊢; omega
      refine
        { x19 := y19, x20 := y20, sp := ysp, al := al, code := cdW b _ (w3 b),
          rwB := (w3 b).rwN_q809l (hV b).rwB, rwX := (w3 b).rwN_q809l (hV b).rwX,
          rwT := (w3 b).rwN_q809l (by rw [az]; have := stkT b 0 32 (by omega); rwa [az] at this),
          m36 := a36, m40 := a40, m44 := a44, m48 := a48, m52 := a52,
          m80 := k80 b 80 (by omega) (by omega), m84 := k80 b 84 (by omega) (by omega),
          m88 := k80 b 88 (by omega) (by omega), m92 := k80 b 92 (by omega) (by omega),
          hb := hb',
          s29 := (savedY b 0 (by omega)).trans (s29 b), s30 := (savedY b 8 (by omega)).trans (s30 b),
          s20 := (savedY b 16 (by omega)).trans (s20 b), s19 := (savedY b 24 (by omega)).trans (s19 b),
          bb := bb, xx := xx, tt := by omega,
          xT := fun i hi h => (hV b).xS i hi (TU _ h),
          xB := (hV b).xB,
          bT := fun i hi h => (hV b).bS i hi (TU _ h) }
    refine finTail_q809l hR B X T ret (fun b => (V b).r 19#5) (fun b => (V b).r 20#5)
      (fun b => (V b).r 29#5) h' (fun b => (V b).m.read32 (at_ B 80))
      (fun b => (V b).m.read32 (at_ B 84)) (fun b => (V b).m.read32 (at_ B 88))
      (fun b => (V b).m.read32 (at_ B 92)) Y tin hra (fun W hW => ?_)
      (hTS := fun b => by rw [TS]; exact hSS b)
    refine cont W (fun b => ⟨h' b, (hY b).2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩)
    have o := hW b
    refine ⟨fun j hj => ?_, o.sp.trans TS, fun i hi => ?_, ?_, o.w0, o.w1, o.w2, o.w3⟩
    · by_cases c19 : j = 19#5
      · rw [c19]; exact o.x19
      by_cases c20 : j = 20#5
      · rw [c20]; exact o.x20
      by_cases c29 : j = 29#5
      · rw [c29]; exact o.x29
      by_cases c30 : j = 30#5
      · rw [c30, o.x30]; exact (hV b).x30.symm
      have : 21 ≤ j.toNat := by
        have a : j.toNat ≠ 19 := fun h => c19 (BitVec.eq_of_toNat_eq h)
        have b : j.toNat ≠ 20 := fun h => c20 (BitVec.eq_of_toNat_eq h)
        omega
      rw [o.keep j this c29 c30]
      exact (hY b).2.2.1 j this c29 c30
    · rw [o.v]; exact (hY b).2.2.2.2.1 i hi
    · refine (w3 b).trans_q809l (o.wr.mono (fun x hx => ?_))
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
  by_cases hu : u = 0
  · -- cbz taken
    refine kpure_q809l hR V7 0x10065ac#64 0x10065bc#64 0x55ac
      (.cbz .W64 false (.gpr 2#5) 0x10#64) (by decide +kernel)
      (fun b => by rw [V7m]; exact cdW b _ (w2 b)) (hra _ (by decide))
      (fun b => (ex_cbz (E b) (V7 b) _ _ 2#5 (by decide) (by rw [V7x2, hu])).trans
        (congrArg (mk (E b) (V7 b)) (show (0x10065ac#64 + 0x10#64 : BitVec 64) = 0x10065bc#64
          by decide))) ?_
    refine join V7 h (fun b => ⟨V7x19 b, V7x20 b, fun j hj h29 _ => V7k b j hj h29, V7sp b,
      fun i _ => by rw [V7v], by rw [V7m]; exact Wrote.refl_q809l _ _,
      by rw [V7m]; exact (k32 b 36 (by omega)).trans (hV b).m36,
      by rw [V7m]; exact (k32 b 40 (by omega)).trans (hV b).m40,
      by rw [V7m]; exact (k32 b 44 (by omega)).trans (hV b).m44,
      by rw [V7m]; exact (k32 b 48 (by omega)).trans (hV b).m48,
      by rw [V7m]; exact (k32 b 52 (by omega)).trans (hV b).m52, (hV b).hb,
      by unfold lastH; rw [if_pos hu]⟩)
  -- the buffered bytes
  have uNe : BitVec.ofNat 64 u ≠ 0#64 := fun h => hu (by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    simp at this; omega)
  refine kpure_q809l hR V7 0x10065ac#64 0x10065b0#64 0x55ac
    (.cbz .W64 false (.gpr 2#5) 0x10#64) (by decide +kernel)
    (fun b => by rw [V7m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => ex_cbz_no (E b) (V7 b) _ _ 2#5 (by decide) (by rw [V7x2]; exact uNe)) ?_
  obtain ⟨V8, hV8⟩ : ∃ V8 : Bool → Vw, V8 = fun b => setR (V7 b) 1#5 (at_ B 56) := ⟨_, rfl⟩
  refine kpure_q809l hR V8 0x10065b0#64 0x10065b4#64 0x55b0
    (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x038#12 false) (by decide +kernel)
    (fun b => by rw [V7m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      have x := ex_addi64 (E b) (V7 b) 0x10065b0#64 0x10065b4#64 1#5 20#5 rfl rfl (by decide)
        0x038#12
      rw [x, hV8, V7x20, show BitVec.zeroExtend 64 (0x038#12) = BitVec.ofNat 64 56 by decide]
      rfl) ?_
  obtain ⟨V9, hV9⟩ : ∃ V9 : Bool → Vw, V9 = fun b => setR (V8 b) 0#5 B := ⟨_, rfl⟩
  have V8m : ∀ b, (V8 b).m = M2 b := fun b => by rw [hV8]; exact V7m b
  refine kpure_q809l hR V9 0x10065b4#64 0x10065b8#64 0x55b4
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) (by decide +kernel)
    (fun b => by rw [V8m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_mov _ _ _ _ _ (by decide) (by decide), hV9,
        show (V8 b).r 20#5 = B by rw [hV8]; exact V7x20 b]
      rfl) ?_
  obtain ⟨Va, hVa⟩ : ∃ Va : Bool → Vw, Va = fun b => setR (V9 b) 30#5 0x10065bc#64 := ⟨_, rfl⟩
  have V9m : ∀ b, (V9 b).m = M2 b := fun b => by rw [hV9]; exact V8m b
  refine kpure_q809l hR Va 0x10065b8#64 0x1006390#64 0x55b8 (.bl 0xfffffffffffffdd8#64)
    (by decide +kernel) (fun b => by rw [V9m]; exact cdW b _ (w2 b)) (hra _ (by decide))
    (fun b => by
      rw [ex_bl, hVa]
      exact congrArg (mk (E b) _) (show (0x10065b8#64 + 0xfffffffffffffdd8#64 : BitVec 64)
        = 0x1006390#64 by decide)) ?_
  have Vam : ∀ b, (Va b).m = M2 b := fun b => by rw [hVa]; exact V9m b
  have wB : ∀ b c n, c + n ≤ 96 → RwN (M2 b) (at_ B c) n := fun b c n hc => (w2 b).rwN_q809l (by
    intro i hi
    rw [at_add_q809l]
    have := (hV b).rwB (c + i) (by omega)
    rwa [at_add_q809l, Nat.zero_add] at this)
  have bm2 : ∀ b, BlkMem (M2 b) B (r b) := fun b => by
    have x := (hV b).bm
    exact ⟨bb, wB b 0 56 (by omega), cdW b _ (w2 b), x.rb, (k32 b 0 (by omega)).trans x.m0,
      (k32 b 4 (by omega)).trans x.m4, (k32 b 8 (by omega)).trans x.m8,
      (k32 b 12 (by omega)).trans x.m12, (k32 b 16 (by omega)).trans x.m16,
      (k32 b 20 (by omega)).trans x.m20, (k32 b 24 (by omega)).trans x.m24,
      (k32 b 28 (by omega)).trans x.m28, (k32 b 32 (by omega)).trans x.m32⟩
  refine partCall hR B T 0x10065bc#64 u r h Va (fun b => ?_) hra (fun W hW => ?_)
  · have Stk_U : ∀ x, Stk T x → InRange (S - 80#64) 80 x := fun x hx => by
      unfold Stk at hx
      rw [T48] at hx
      rw [← hU]; unfold InRange at hx ⊢; omega
    refine
      { u1 := by omega, u2 := by omega, x0 := by rw [hVa, hV9]; rfl,
        x1 := by rw [hVa, hV9, hV8]; rfl,
        x2 := by rw [hVa, hV9, hV8]; exact V7x2 b, x30 := by rw [hVa]; rfl,
        sp := by rw [hVa, hV9, hV8]; exact V7sp b, al := al, lo := by omega,
        stk := ?_, bm := by rw [Vam]; exact bm2 b, rwB := by rw [Vam]; exact wB b 0 96 (by omega),
        sB := fun i hi h => (hV b).bS i hi (Stk_U _ h),
        m36 := by rw [Vam]; exact (k32 b 36 (by omega)).trans (hV b).m36,
        m40 := by rw [Vam]; exact (k32 b 40 (by omega)).trans (hV b).m40,
        m44 := by rw [Vam]; exact (k32 b 44 (by omega)).trans (hV b).m44,
        m48 := by rw [Vam]; exact (k32 b 48 (by omega)).trans (hV b).m48,
        m52 := by rw [Vam]; exact (k32 b 52 (by omega)).trans (hV b).m52, hb := (hV b).hb }
    rw [Vam, T48]
    exact (w2 b).rwN_q809l (fun i hi => stk b i (by omega))
  · choose h' hW' using hW
    refine join W h' (fun b => ?_)
    have o := hW' b
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 30#5 → (W b).r j = (V7 b).r j := fun j hj h30 => by
      have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
      rw [o.keep j hj, hVa, hV9, hV8]
      simp only [setR_r, set, if_neg h30, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide))]
    have bytes : ChachaPolyCt.readBytes (Va b).m (at_ B 56) u
        = ChachaPolyCt.readBytes (V b).m (at_ B 56) u := by
      unfold ChachaPolyCt.readBytes
      refine List.map_congr_left (fun i hi => ?_)
      rw [List.mem_range] at hi
      show (Va b).m.read8 (at_ B 56 + BitVec.ofNat 64 i) = (V b).m.read8 (at_ B 56 + BitVec.ofNat 64 i)
      rw [Vam, at_add_q809l]
      exact (wU2 b).rd _ (by rw [hU]; exact (hV b).bS _ (by omega))
    refine ⟨?_, ?_, fun j hj h29 h30 => ?_, o.sp, fun i hi => ?_, ?_, o.m36, o.m40, o.m44, o.m48,
      o.m52, o.hb, ?_⟩
    · rw [kk _ (by decide) (by decide)]; exact V7x19 b
    · rw [kk _ (by decide) (by decide)]; exact V7x20 b
    · rw [kk j (by omega) h30]; exact V7k b j hj h29
    · rw [o.v i hi, show (Va b).v = (V b).v by rw [hVa, hV9, hV8]; exact V7v b]
    · have := o.wr
      rw [Vam] at this
      refine this.mono (fun x hx => ?_)
      rcases hx with hx | hx
      · exact Or.inl hx
      · unfold Stk at hx
        rw [T48] at hx
        exact Or.inr hx
    · unfold lastH
      rw [if_neg hu, ← bytes]
      exact o.val

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinC
/-!
# q772 Poly1305: the contract of `CRYPTO_poly1305_finish` for `Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem at_at (A : BitVec 64) (c d : Nat) : at_ (at_ A c) d = at_ A (c + d) := at_add_q809l A c d

theorem accumulate_lt (R : Nat) (L : List (BitVec 8)) : accumulate R 0 L < p1305 := by
  have hp : 0 < p1305 := by decide
  have : ∀ (l : List Nat) (a : Nat), a < p1305 → l.foldl
      (fun a i => R * (a + leBytesToNum ((L.drop (16 * i)).take 16 ++ [1#8])) % p1305) a < p1305 := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons x xs ih => intro a _; exact ih _ (Nat.mod_lt _ hp)
  exact this _ 0 hp

/-- The accumulator after `finish` has absorbed the buffer is that of the whole message. -/
theorem final_acc {m : Memory} {q : BitVec 64} {key msg : List (BitVec 8)} {u : Nat} {h' : L5}
    (R : MemRep m q key msg) (hu : u = msg.length % 16)
    (H : lastH m (at_ q (off q)) u (rOf m (at_ q (off q))) (hOf m (at_ q (off q))) h') :
    lv h' % p1305 = accumulate (clamp (leBytesToNum (key.take 16))) 0 msg := by
  have lt := accumulate_lt (clamp (leBytesToNum (key.take 16))) msg
  rw [← Nat.mod_eq_of_lt lt]
  unfold lastH at H
  by_cases h0 : u = 0
  · rw [if_pos h0] at H
    rw [H, R.acc, List.take_of_length_le (l := msg) (by omega)]
  · rw [if_neg h0] at H
    have buf := R.buf
    rw [← hu] at buf
    rw [H, buf, R.rv]
    have dl : (msg.drop (msg.length / 16 * 16)).length = u := by rw [List.length_drop]; omega
    have tl : (msg.take (msg.length / 16 * 16)).length = 16 * (msg.length / 16) := by
      rw [List.length_take]; omega
    conv => rhs; rw [← List.take_append_drop (msg.length / 16 * 16) msg]
    rw [accumulate_append _ _ _ _ _ tl, accumulate_short _ _ _ (by omega) (by omega),
      Nat.mod_mod, Nat.mul_mod, Nat.add_mod, R.acc, ← Nat.add_mod, ← Nat.mul_mod]

theorem tag_tail {m : Memory} {q : BitVec 64} {key msg : List (BitVec 8)}
    (R : MemRep m q key msg) :
    leBytesToNum ((key.drop 16).take 16)
      = (m.read32 (at_ (at_ q (off q)) 80)).toNat + 2 ^ 32 * (m.read32 (at_ (at_ q (off q)) 84)).toNat
        + 2 ^ 64 * (m.read32 (at_ (at_ q (off q)) 88)).toNat
        + 2 ^ 96 * (m.read32 (at_ (at_ q (off q)) 92)).toNat := by
  have kl := R.klen
  rw [List.take_of_length_le (by rw [List.length_drop]; omega), ← R.tail, block_val]
  have w : ∀ j, word4 m (at_ (at_ q (off q)) 80) 0 j
      = (m.read32 (at_ (at_ q (off q)) (80 + 4 * j))).toNat := fun j => by
    unfold word4
    rw [Nat.mul_zero, Nat.zero_add, at_at]
  rw [w 0, w 1, w 2, w 3]

/-- Four little-endian words are the 16 bytes of the number. -/
theorem words_bytes (m : Memory) (X : BitVec 64) (N : Nat)
    (w0 : m.read32 (at_ X 0) = BitVec.ofNat 32 (N % 2 ^ 32))
    (w1 : m.read32 (at_ X 4) = BitVec.ofNat 32 (N / 2 ^ 32 % 2 ^ 32))
    (w2 : m.read32 (at_ X 8) = BitVec.ofNat 32 (N / 2 ^ 64 % 2 ^ 32))
    (w3 : m.read32 (at_ X 12) = BitVec.ofNat 32 (N / 2 ^ 96 % 2 ^ 32)) :
    ChachaPolyCt.readBytes m X 16 = numTo16LeBytes N := by
  have byte : ∀ (a : BitVec 64) (i : Nat), i < 4 →
      m.read8 (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 ((m.read32 a).toNat / 256 ^ i) :=
    fun a i hi => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, read32_toNat]
      have h0 := (m.read8 (a + BitVec.ofNat 64 0)).isLt
      have h1 := (m.read8 (a + BitVec.ofNat 64 1)).isLt
      have h2 := (m.read8 (a + BitVec.ofNat 64 2)).isLt
      have h3 := (m.read8 (a + BitVec.ofNat 64 3)).isLt
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega
  unfold ChachaPolyCt.readBytes numTo16LeBytes
  refine List.map_congr_left (fun i hi => ?_)
  rw [List.mem_range] at hi
  have e : X + BitVec.ofNat 64 i = at_ X (4 * (i / 4)) + BitVec.ofNat 64 (i % 4) := by
    show at_ X i = at_ (at_ X (4 * (i / 4))) (i % 4)
    rw [at_at]; congr 1; omega
  show m.read8 (X + BitVec.ofNat 64 i) = _
  rw [e, byte _ _ (Nat.mod_lt _ (by omega))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul]
    simp only [w0, w1, w2, w3, BitVec.toNat_ofNat]
    omega

theorem returnSites_finish : returnSites polyFinishAddr = [0x1004288#64] := by
  decide +kernel

theorem lt_finish {ra : BitVec 64} (h : ra ∈ returnSites polyFinishAddr) : ra.toNat < 0x1006000 := by
  rw [returnSites_finish] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rw [h]; decide

set_option maxHeartbeats 4000000 in
/-- `CRYPTO_poly1305_finish` satisfies its contract for `Rep`. -/
theorem finish_ct_q809l_oai (k : State → State) :
    PlainCall (kernelProgram k) polyFinishAddr pFinishShape
      (fun p s => PolyHolds Rep p.arg.q p.arg.mlen s ∧ BufDisjoint (stBuf p.arg.q) (p.arg.x, 16))
      (fun p s₀ => plainSecOut p.sec p.stackLo (pFinishShape p) (fun _ => False) s₀)
      (fun p s₀ s => ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes s₀.mem p.arg.q 512) key m →
        ChachaPolyCt.readBytes s.mem p.arg.x 16 = poly1305Mac m key) := by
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
  have hpc : ∀ b, (E b).pc = 0x100658c#64 :=
    @both (fun s => s.pc = 0x100658c#64) hpc1 (by rw [← hlow.2.2.2.2.2.2.2.2.1]; exact hpc1)
  have hsp : s2.sp = s1.sp := (hlow.2.2.2.2.2.2.2.1).symm
  have pre : ∀ b, PlainPre p.sec p.stackLo (pFinishShape p) (E b) :=
    @both (fun s => PlainPre p.sec p.stackLo (pFinishShape p) s) hpre1 hpre2
  have hph : ∀ b, PolyHolds Rep p.arg.q p.arg.mlen (E b) :=
    @both (fun s => PolyHolds Rep p.arg.q p.arg.mlen s) hph1 hph2
  have hR : Run E E := ⟨hrun, hdit⟩
  obtain ⟨ra, hrad⟩ : ∃ ra, ra = s1.regs.read 30 := ⟨_, rfl⟩
  have h30 : s2.regs.read 30 = s1.regs.read 30 := by
    obtain ⟨-, -, -, -, -, h, -⟩ := hpre1
    exact (hlow.1 30 h).symm
  have hra : ∀ b, (E b).regs.read 30 = ra :=
    @both (fun s => s.regs.read 30 = ra) hrad.symm (by rw [h30]; exact hrad.symm)
  have ralt : ra.toNat < 0x1006000 := by rw [hrad]; exact lt_finish hra1
  have hraNe : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (E b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact ne_ra ralt h
  obtain ⟨q, hq⟩ : ∃ q, q = p.arg.q := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = p.arg.x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s1.sp := ⟨_, rfl⟩
  have spE : ∀ b, (E b).sp = S := @both (fun s => s.sp = S) hS.symm (by rw [hsp]; exact hS.symm)
  have x0 : ∀ b, (E b).regs.regs 0#5 = q := fun b => by
    rw [hq]; exact (pre b).1.1 0 (by simp [pFinishShape]) (by omega)
  have x1 : ∀ b, (E b).regs.regs 1#5 = x := fun b => by
    rw [hx]; exact (pre b).1.1 1 (by simp [pFinishShape]) (by omega)
  have bq : q.toNat + 512 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    rw [hq]; exact (h (stBuf p.arg.q) (by simp [pFinishShape, stBuf])).2
  have bx : x.toNat + 16 ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, h, -⟩ := pre false
    rw [hx]; exact (h (p.arg.x, 16) (by simp [pFinishShape])).2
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
    exact h (stBuf p.arg.q) (by simp [pFinishShape]) y (by rw [← hq]; exact hy)
  have need : p.stackLo.toNat + 1024 ≤ S.toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := pre false
    rw [spE] at h; exact h
  have Sl := S.isLt
  have sub : (S - 80#64).toNat = S.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; rfl
  have inStk : ∀ b a, InRange (S - 80#64) 80 a → stackBelow p.stackLo (E b).sp a := fun b a ha => by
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
  have xin : ∀ j, j < 16 → InBuf (p.arg.x, 16) (at_ x j) := fun j hj => by
    show InRange p.arg.x 16 (at_ x j)
    rw [← hx]; exact inr x 16 j bx hj
  have fin : ∀ b, FinIn (ofState (E b)) B x S ra q u (rOf (E b).mem B) (hOf (E b).mem B) := fun b => by
    obtain ⟨key, msg, hl, R⟩ := mr b
    have rwB : RwN (E b).mem (at_ B 0) 96 := fun j hj => by
      rw [at_add_q809l, Nat.zero_add]; exact rwq b _ (Bq j hj)
    have bm : BlkMem (E b).mem B (rOf (E b).mem B) := by
      rw [hB]
      exact blkMem_of R (by rw [← hB, Bn]; omega)
        (by rw [← hB]; exact fun j hj => rwB j (by omega)) (code_of_loaded_q809l (hiE b))
    have w : ∀ c, (E b).mem.read32 (at_ B c) = BitVec.ofNat 32 ((E b).mem.read32 (at_ B c)).toNat :=
      fun c => ofNat_toNat32 _
    refine
      { x0 := x0 b, qB := hB.symm, x1 := x1 b, x30 := hra b, sp := spE b, al := al, lo := by omega,
        ult := by omega, used := used b, bm := bm, rwB := rwB, rwX := ?_, stk := ?_, xx := bx,
        xS := ?_, bS := ?_, xB := ?_, m36 := w 36, m40 := w 40, m44 := w 44, m48 := w 48,
        m52 := w 52, hb := ?_ }
    · intro j hj
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := pre b
      show IsRw (E b).mem (at_ (at_ x 0) j)
      rw [at_at, Nat.zero_add]
      exact h (p.arg.x, 16) (by simp [pFinishShape]) _ (xin j hj)
    · intro j hj
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := pre b
      refine (h.2 _ (inStk b _ ?_)).1
      exact inRange_add _ 80 j (by omega) hj
    · intro j hj ha
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre b
      exact h (p.arg.x, 16) (by simp [pFinishShape]) _ (xin j hj) (inStk b _ ha)
    · intro j hj ha
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := pre b
      refine h (stBuf p.arg.q) (by simp [pFinishShape]) (at_ B j) ?_ (inStk b _ ha)
      show InRange p.arg.q 512 (at_ B j)
      rw [← hq]; exact Bq j hj
    · intro j hj ha
      refine hdis (at_ x j) ?_ (xin j hj)
      show InRange p.arg.q 512 (at_ x j)
      rw [← hq]
      unfold InRange at ha ⊢
      rw [toNat_at B 0 (by omega)] at ha
      omega
    · rw [hB]; exact R.hb
  -- run it
  have goalR : Reach k E E (fun T => ∀ b, Ret (Foot (pFinishShape p) p.stackLo (E b).sp) (E b) (T b)
      ∧ ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
        ChachaPolyCt.readBytes (T b).mem p.arg.x 16 = poly1305Mac m key) := by
    have start : E = fun b => mk (E b) (ofState (E b)) 0x100658c#64 := by
      funext b; rw [← hpc b]; exact (mk_ofState _).symm
    have key := finExec (k := k) (s₀ := E) (Q := fun T => ∀ b,
        Ret (Foot (pFinishShape p) p.stackLo (E b).sp) (E b) (T b)
        ∧ ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
          ChachaPolyCt.readBytes (T b).mem p.arg.x 16 = poly1305Mac m key)
      (E := E) hR q B x S ra u (fun b => rOf (E b).mem B) (fun b => hOf (E b).mem B)
      (fun b => ofState (E b)) fin hraNe (fun W hW => ?_)
    · have e : (fun b => mk (E b) (ofState (E b)) 0x100658c#64) = E := start.symm
      rw [e] at key
      exact key
    refine Reach.done_q809l (fun b => Or.inl ⟨hrun b, (hra b).symm, ?_⟩) (fun b => ?_)
    · obtain ⟨_, -, F⟩ := hW b
      exact F.sp.trans (spE b).symm
    obtain ⟨h', H, F⟩ := hW b
    refine ⟨⟨(hra b).symm, fun i hi => F.keep i (by omega), F.sp.trans (spE b).symm,
      fun i h8 _ => by
        show (⟨(W b).v⟩ : VRegFile).read i = _
        exact F.v i (fun e => by rw [e] at h8; simp at h8),
      rfl, rfl, rfl, rfl, rfl, rfl, F.wr.mono (fun a ha => ?_)⟩, fun key msg hr => ?_⟩
    · rcases ha with ha | ha | ha
      · refine Or.inl ⟨stBuf p.arg.q, by simp [pFinishShape], ?_⟩
        show InRange p.arg.q 512 a
        rw [← hq]
        unfold InRange at ha ⊢
        rw [toNat_at B 36 (by omega)] at ha
        omega
      · refine Or.inl ⟨(p.arg.x, 16), by simp [pFinishShape], ?_⟩
        show InRange p.arg.x 16 a
        rw [← hx]; exact ha
      · exact Or.inr (inStk b a ha)
    · rw [← hq] at hr
      rw [← hx]
      have R := (rep_iff _ _ _ _).mp hr
      have uu : u = msg.length % 16 := by
        have h1 := R.used
        rw [← hB, used b, BitVec.toNat_ofNat] at h1
        omega
      have acc := final_acc (u := u) (h' := h') R uu (hB ▸ H)
      have tl := tag_tail R
      rw [← hB] at tl
      have N : tagNum h' ((E b).mem.read32 (at_ B 80)) ((E b).mem.read32 (at_ B 84))
            ((E b).mem.read32 (at_ B 88)) ((E b).mem.read32 (at_ B 92))
          = accumulate (clamp (leBytesToNum (key.take 16))) 0 msg
            + leBytesToNum ((key.drop 16).take 16) := by
        unfold tagNum
        rw [tl, ← acc]
        rfl
      unfold poly1305Mac
      rw [← N]
      exact words_bytes _ _ _ F.w0 F.w1 F.w2 F.w3
  exact (by rw [← E1, ← E2]; exact leaf_finish (extra := fun b s =>
    ∀ key m, Rep p.arg.q (ChachaPolyCt.readBytes (E b).mem p.arg.q 512) key m →
      ChachaPolyCt.readBytes s.mem p.arg.x 16 = poly1305Mac m key) hlowE hiE hrun pre goalR)

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.finish_ct_q809l_oai := @Q772.Poly.finish_ct_q809l_oai
