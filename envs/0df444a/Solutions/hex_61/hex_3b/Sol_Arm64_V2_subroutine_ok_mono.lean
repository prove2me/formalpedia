-- Prove2me | solution 1 for Arm64.V2.subroutine_ok_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:46:16.362531+00:00
-- url     : https://prove2.me/submissions/4b5cd3e7-7faf-49bf-9219-7b6ef0f5813b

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

theorem step_running {E : Ext} {cpu : Cpu} {prog : Program} {s t : State}
    (h : Step E cpu prog s t) : s.status = .Running := by
  cases h <;> assumption

/-! ## v1 → v2 -/

/-! ## Larger extension, more capable CPU -/

/-- `cpu'` reports every bit `cpu` reports, and the same `MIDR_EL1`. -/
def Cpu.Le (cpu cpu' : Cpu) : Prop :=
  (∀ b, cpu.has b = true → cpu'.has b = true) ∧ cpu'.midr = cpu.midr

theorem hasAll_mono {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu') {bs : List HwcapBit}
    (h : cpu.hasAll bs = true) : cpu'.hasAll bs = true := by
  simp only [Cpu.hasAll, List.all_eq_true] at h ⊢
  exact fun b hb => hle.1 b (h b hb)

theorem step_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu')
    {prog : Program} {s t : State} (h : Step E cpu prog s t) (hg : Good t) :
    Step E' cpu' prog s t := by
  cases h with
  | exec h_run h_fetch =>
    rename_i d
    -- A step that raised `SIGILL` is not `Good`.
    have hall : cpu.hasAll d.reqs = true := by
      cases hn : cpu.hasAll d.reqs
      · simp only [execDecoded, hn] at hg
        exact absurd rfl (hg.2 _)
      · rfl
    unfold fetchMem at h_fetch
    split at h_fetch
    · simp at h_fetch
    · split at h_fetch
      · simp at h_fetch
      · split at h_fetch
        · simp at h_fetch
        · rename_i h1 h2 h3
          unfold decode at h_fetch
          split at h_fetch
          · -- a v1 instruction
            rename_i i hdec
            simp only [Option.some.injEq] at h_fetch
            subst h_fetch
            have hf : fetchMem E' prog s.mem s.pc = some (.base i) := by
              unfold fetchMem decode; simp [h1, h2, h3, hdec]
            have hall' : cpu'.hasAll (Decoded.base (E := E') i).reqs = true :=
              hasAll_mono hle hall
            have hge : execDecoded cpu prog (Decoded.base (E := E) i) s = execBase cpu prog i s := by
              unfold execDecoded; rw [if_pos hall]
            have hge' : execDecoded cpu' prog (Decoded.base (E := E') i) s =
                execBase cpu' prog i s := by
              unfold execDecoded; rw [if_pos hall']
            rw [hge] at hg
            have hb : execBase cpu' prog i s = execBase cpu prog i s := by
              unfold execBase
              split
              · rename_i sysreg rt
                by_cases hm : sysreg = midrSysReg
                · by_cases hcp : cpu.has Hwcap.CPUID = true
                  · simp [hm, hcp, hle.1 _ hcp, hle.2]
                  · -- `cpu` raised SIGILL: not `Good`.
                    exfalso
                    simp only [execBase, hm, if_true, hcp] at hg
                    exact hg.2 _ rfl
                · simp [hm]
              · rfl
            rw [hge, ← hb, ← hge']
            exact Step.exec h_run hf
          · -- an extension instruction
            rename_i hdec
            obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h_fetch
            obtain ⟨i', hi', hreq, hexec⟩ := hE _ _ hi
            have hf : fetchMem E' prog s.mem s.pc = some (.ext i') := by
              unfold fetchMem decode; simp [h1, h2, h3, hdec, hi']
            have hall' : cpu'.hasAll (Decoded.ext (E := E') i').reqs = true := by
              simp only [Decoded.reqs, hreq]; exact hasAll_mono hle hall
            have hx : execDecoded cpu' prog (Decoded.ext (E := E') i') s =
                execDecoded cpu prog (Decoded.ext (E := E) i) s := by
              simp only [Decoded.reqs] at hall hall'
              simp only [execDecoded, Decoded.reqs, hall', hall, if_true, hexec]
            rw [← hx]
            exact Step.exec h_run hf
  | halt_unmapped => exact absurd rfl hg.1
  | externHook h_run h_ext h_keep h_symtab => exact Step.externHook h_run h_ext h_keep h_symtab
  | extern_fault => exact absurd rfl (hg.2 _)

theorem steps_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu} (hle : Cpu.Le cpu cpu')
    {prog : Program} {s t : State} (h : Steps E cpu prog s t) (hg : Good t) :
    Steps E' cpu' prog s t := by
  induction h with
  | refl => exact Steps.refl _
  | step h1 h2 ih =>
    rename_i s1 s2 s3
    have hg2 : Good s2 := by
      cases h2 with
      | refl => exact hg
      | step h3 _ => exact good_of_running (step_running h3)
    exact Steps.step (step_mono hE hle h1 hg2) (ih hg)

/-- **Monotonicity.** A v2 `subroutine_ok` stays true for a larger extension and for a CPU that
reports more capability bits (with the same `MIDR_EL1`). -/
theorem subroutine_ok_mono {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu}
    (hle : Cpu.Le cpu cpu') {α : Type} {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : subroutine_ok E cpu prog entry spec) : subroutine_ok E' cpu' prog entry spec := by
  intro x R s0 hpc hrun hpre hsp hcode
  obtain ⟨sf, hsteps, hout⟩ := h x R s0 hpc hrun hpre hsp hcode
  exact ⟨sf, steps_mono hE hle hsteps (good_of_outcome hout), hout⟩

end Arm64.V2.TransferDev

open Arm64 Arm64.V2 in
theorem solution {E E' : Ext} (hE : E.Extends E') {cpu cpu' : Cpu}
    (hle : (∀ b, cpu.has b = true → cpu'.has b = true) ∧ cpu'.midr = cpu.midr) {α : Type}
    {prog : Program} {entry : BitVec 64} {spec : Spec α}
    (h : subroutine_ok E cpu prog entry spec) : subroutine_ok E' cpu' prog entry spec :=
  Arm64.V2.TransferDev.subroutine_ok_mono hE hle h
