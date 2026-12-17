-- Prove2me | solution 1 for ChachaPolyCt.Inst.treach_svc_place
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:20:27.887252+00:00
-- url     : https://prove2.me/submissions/7ea97388-1fa7-4936-ac98-95cb89df0ec9

import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean

section
section
/-!
# Instance layer, part K: system calls under a deterministic kernel

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `svc #0`: its effects,
the kernel's result under `KernelOk` for `brk`, `munmap`, `mprotect`, `mmap`, `mremap`, normal
returns, the cross-run agreement of the non-placing calls, and one `svc #0` in lockstep. Lifted
from q812 (Svc, L2Kern).
-/

open Arm64 Arm64Ct

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## The `svc` instruction and its effects -/

theorem instEffects_svc_dev (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split
  · rfl
  · rfl

theorem linuxSvcEffects_regOnly_dev (s s' : State) (nr : BitVec 64) (hnr : s.regs.read 8 = nr)
    (ho : RegOnly nr) (hst : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs nr (svcArgs s s' nr)] := by
  have r8 : s.readReg64 Reg.x8 = nr := by rw [← hnr]; rfl
  unfold linuxSvcEffects svcArgs
  rw [r8, hst]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem svcArgs_eq_dev {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by
  unfold svcArgs
  rw [ha 0 (by decide), ha 1 (by decide), ha 2 (by decide), ha 3 (by decide), ha 4 (by decide),
    ha 5 (by decide), hr]

theorem clean_svcObs_dev (nr : BitVec 64) (l : List (BitVec 64)) :
    Arm64Ct.Clean [.svcObs nr l] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

/-! ## The kernel's result at each call -/

/-! ## Normal returns -/

/-! ## Cross-run agreement of the non-placing calls -/

/-! ## One `svc #0` in lockstep -/

theorem treach_svc_dev {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some (.system false 0#16) := by
    intro b
    rw [hpc b, Arm64Ct.fetch_of_codeAt (kernelProgram k) (hg b).1 pcv o ha ho h4 hal hlen]
    exact hdec
  have hcl' : Arm64Ct.Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) :=
    Step.exec_svc (hg b).2.1 (hf b) ⟨k (S b), rfl, rfl⟩
  have e : stepEffects (kernelProgram k) (S b) (wrapSvcState (S b) (k (S b))) =
      .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [instEffects_svc_dev, he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem treach_svc_regOnly_dev {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : RegOnly nr)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (hnr : ∀ b, (S b).regs.read 8 = nr) (harg : ArgEq (S false) (S true))
    (hret : (k (S false)).regs.read 0 = (k (S true)).regs.read 0)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  have he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) =
      [.svcObs nr (svcArgs (S false) (wrapSvcState (S false) (k (S false))) nr)] := by
    intro b
    rw [linuxSvcEffects_regOnly_dev _ _ nr (hnr b) hnro (by exact hrun b)]
    cases b
    · rfl
    · exact congrArg (fun l => [Effect.svcObs nr l])
        (svcArgs_eq_dev (s₁' := wrapSvcState (S false) (k (S false)))
          (s₂' := wrapSvcState (S true) (k (S true))) nr harg hret).symm
  exact treach_svc_dev hal hlen pcv o _ hdec ha ho h4 hg hpc hns he (clean_svcObs_dev _ _) h

theorem treach_svc_place_dev {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hk : Arm64Ct.KernelOk k) (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : nr = 216#64 ∨ nr = 222#64)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (hnr : ∀ b, (S b).regs.read 8 = nr) (hpv : Arm64Ct.PlacementView (S false) (S true))
    (hrun : (k (S false)).status = .Running)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  have hat : Arm64Ct.AtPlacementCall (S false) := by
    unfold Arm64Ct.AtPlacementCall
    rw [hnr false]
    rcases hnro with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨hr0, hst⟩ := hk.2 _ _ hat hpv
  refine treach_svc_regOnly_dev hal hlen pcv o nr ?_ hdec ha ho h4 hg hpc hns hnr hpv.1 hr0 ?_ h
  · rcases hnro with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · intro b
    cases b
    · exact hrun
    · rw [← hst]; exact hrun

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hk : Arm64Ct.KernelOk k) (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : nr = 216#64 ∨ nr = 222#64)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (hnr : ∀ b, (S b).regs.read 8 = nr) (hpv : Arm64Ct.PlacementView (S false) (S true))
    (hrun : (k (S false)).status = .Running)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by
  apply ChachaPolyCt.Inst.treach_svc_place_dev <;> assumption

end
