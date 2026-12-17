-- Prove2me | solution 1 for ChachaPolyCt.Inst.plainCall_of_treach
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:26.395402+00:00
-- url     : https://prove2.me/submissions/b47f7f3a-6966-4941-b24b-ad925438bbf2

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

/-! ## One lockstep step of the executable's code -/

/-! ## Calls -/

theorem h_frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr,
    gotLen, libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem h_envKept_of_plain {sec : Secrets} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (hpre : PlainPre sec lo sh s₀) (hpost : PlainPost lo sh s₀ s) : EnvKept s₀ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfz, hst⟩ := hpre
  obtain ⟨-, hfr, hpk, -, htp, -⟩ := hpost
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => (hfr a ?_).2.2⟩
  rintro (⟨y, hy, hx⟩ | hx)
  · exact hfz y hy a hx ha
  · exact (hst.2.2 a hx).2 (h_frozen_image ha)

theorem plainCall_of_treach_dev (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) (s : Bool → State), (∀ b, (s b).pc = entry) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites entry ∧ PlainPre p.sec p.stackLo (sh p) (s b) ∧
        pre p (s b)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (fun S' =>
        (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
        Arm64Ct.LowEq (secOut p (s false)) (S' false) (S' true) ∧
        ∀ b, (S' b).dit = (s b).dit ∧ PlainPost p.stackLo (sh p) (s b) (S' b) ∧
          post p (s b) (S' b))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by
  unfold PlainCall ChachaPolyCt.CtCall Arm64Ct.CtCall
  refine Arm64Ct.ctCallOut_of_treach k ?_
  intro p s hpc hrun hil hns hpre hlow
  obtain ⟨tr, S', hr, he, hcs, hl1, hl2, hlo, hpo⟩ :=
    H p s hpc hrun hil hns (fun b => ⟨(hpre b).1, (hpre b).2.1, (hpre b).2.2.1, (hpre b).2.2.2.1,
      (hpre b).2.2.2.2.1, (hpre b).2.2.2.2.2⟩) hlow
  refine ⟨tr, S', hr, he, hcs, hl1, hl2, (), hlo, fun b => ⟨?_, (hpo b).1, (hpo b).2⟩⟩
  exact h_envKept_of_plain (hpre b).2.2.2.2.1 (hpo b).2.1

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) (s : Bool → State), (∀ b, (s b).pc = entry) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites entry ∧ PlainPre p.sec p.stackLo (sh p) (s b) ∧
        pre p (s b)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (fun S' =>
        (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
        Arm64Ct.LowEq (secOut p (s false)) (S' false) (S' true) ∧
        ∀ b, (S' b).dit = (s b).dit ∧ PlainPost p.stackLo (sh p) (s b) (S' b) ∧
          post p (s b) (S' b))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by
  apply ChachaPolyCt.Inst.plainCall_of_treach_dev <;> assumption

end
