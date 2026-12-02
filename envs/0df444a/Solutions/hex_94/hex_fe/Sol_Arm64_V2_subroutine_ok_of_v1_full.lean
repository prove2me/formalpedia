-- Prove2me | solution 1 for Arm64.V2.subroutine_ok_of_v1_full
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:46:16.480123+00:00
-- url     : https://prove2.me/submissions/7d41f3fd-ceed-4593-bd69-53eed164fe46

import Definitions.hex_94.hex_f0.Def_Arm64V2_Hoare

namespace Arm64.V2.TransferDev


/-- A state no judgment rejects outright: not halted, not faulted. Every terminal outcome a
judgment accepts (normal return, panic, exit, out of memory) is `Good`. -/
def Good (s : State) : Prop :=
  s.status ≠ .Halted ∧ ∀ m, s.status ≠ .Exception m

theorem good_of_running {s : State} (h : s.status = .Running) : Good s := by
  refine ⟨?_, ?_⟩ <;> intros <;> simp_all

theorem good_of_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp} {s0 sf : State}
    (h : SubroutineOutcome spec x R s0 sf) : Good sf := by
  rcases h with ⟨⟨_, _, hst⟩, _⟩ | ⟨hst, _⟩ | ⟨c, hst, _⟩ | ⟨hst, _⟩ <;>
    exact ⟨by simp [hst], by intro m; simp [hst]⟩

theorem v1_step_running {prog : Program} {s t : State} (h : Arm64.Step prog s t) :
    s.status = .Running := by
  cases h <;> assumption

/-- v1 leaves an EL0 `MIDR_EL1` read unmodeled: the run faults. -/
theorem v1_midr_faults (prog : Program) (rt : Reg) (s : State) :
    (prog.evalInst (.sysReg true midrSysReg rt) s).status =
      .Exception "unmodeled system register" := by
  rfl

theorem fetchMem_of_v1 {E : Ext} {prog : Program} {m : Memory} {pc : BitVec 64} {i : Arm64.Instr}
    (h : prog.fetchMem m pc = some i) : fetchMem E prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold fetchMem decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

/-! ## v1 → v2 -/

/-- On a CPU reporting every capability bit, a v1 step that does not halt or fault is a v2 step,
for every extension. -/
theorem step_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {prog : Program}
    {s t : State} (h : Arm64.Step prog s t) (hg : Good t) : Step E cpu prog s t := by
  cases h with
  | exec h_run h_fetch =>
    rename_i inst
    have hf := fetchMem_of_v1 (E := E) h_fetch
    have hx : execDecoded cpu prog (Decoded.base (E := E) inst) s = prog.evalInst inst s := by
      have hall : cpu.hasAll (Decoded.base (E := E) inst).reqs = true := by
        simp [Cpu.hasAll, hcpu]
      simp only [execDecoded, hall, if_true, execBase]
      split
      · rename_i sysreg rt
        split
        · rename_i hm
          subst hm
          exact absurd (v1_midr_faults prog rt s) (hg.2 _)
        · rfl
      · rfl
    rw [← hx]
    exact Step.exec h_run hf
  | halt_unmapped => exact absurd rfl hg.1
  | externHook h_run h_ext h_keep h_symtab => exact Step.externHook h_run h_ext h_keep h_symtab
  | extern_fault => exact absurd rfl (hg.2 _)

theorem steps_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {prog : Program}
    {s t : State} (h : Arm64.Steps prog s t) (hg : Good t) : Steps E cpu prog s t := by
  induction h with
  | refl => exact Steps.refl _
  | step h1 h2 ih =>
    rename_i s1 s2 s3
    have hg2 : Good s2 := by
      cases h2 with
      | refl => exact hg
      | step h3 _ => exact good_of_running (v1_step_running h3)
    exact Steps.step (step_of_v1 hcpu h1 hg2) (ih hg)

/-- **v1 proofs carry over.** A v1 `subroutine_ok` holds in v2, for every extension and every
CPU reporting every capability bit. -/
theorem subroutine_ok_of_v1 {E : Ext} {cpu : Cpu} (hcpu : ∀ b, cpu.has b = true) {α : Type}
    {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : Arm64.subroutine_ok prog entry spec) : subroutine_ok E cpu prog entry spec := by
  intro x R s0 hpc hrun hpre hsp hcode
  obtain ⟨sf, hsteps, hout⟩ := h x R s0 hpc hrun hpre hsp hcode
  exact ⟨sf, steps_of_v1 hcpu hsteps (good_of_outcome hout), hout⟩

/-! ## Larger extension, more capable CPU -/

theorem Cpu.full_has (m : BitVec 64) (b : HwcapBit) : (Cpu.full m).has b = true := by
  cases b with
  | mk w n =>
    cases w <;> simp only [Cpu.has, Cpu.full] <;> rw [BitVec.getLsbD_allOnes] <;> simp [n.isLt]

/-- **v1 proofs carry over**, stated for `Cpu.full`. -/
theorem subroutine_ok_of_v1_full {E : Ext} (m : BitVec 64) {α : Type} {prog : Program}
    {entry : BitVec 64} {spec : Spec α} (h : Arm64.subroutine_ok prog entry spec) :
    subroutine_ok E (Cpu.full m) prog entry spec :=
  subroutine_ok_of_v1 (Cpu.full_has m) h

end Arm64.V2.TransferDev

open Arm64 Arm64.V2 in
theorem solution {E : Ext} (m : BitVec 64) {α : Type} {prog : Program}
    {entry : BitVec 64} {spec : Spec α} (h : Arm64.subroutine_ok prog entry spec) :
    subroutine_ok E (Cpu.full m) prog entry spec :=
  Arm64.V2.TransferDev.subroutine_ok_of_v1_full m h
