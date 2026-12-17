-- Prove2me | solution 1 for ChachaPolyCt.Inst.treach_tail
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:26.702348+00:00
-- url     : https://prove2.me/submissions/f29aaeb6-b821-438d-8140-aadcb9bfc2a3

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_6d.hex_24.Thm_Arm64Ct_runTo_of_reaches
import Theorems.hex_c3.hex_18.Thm_Arm64Ct_runTo_stop
import Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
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

theorem treach_tail_dev {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  have hex : ∀ b, ∃ U tr, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) U tr := fun b =>
    Arm64Ct.runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b)
      (hns b) (hpre b) (hpre b) (Arm64Ct.lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  have eC : ∀ b, Arm64Ct.CallStop (T b) = Arm64Ct.CallStop (s b) := by
    intro b; funext u; unfold Arm64Ct.CallStop; rw [h30 b, hsp b]
  have eN : ∀ b, Arm64Ct.NStop Outer (T b) = Arm64Ct.NStop Outer (s b) := by
    intro b; funext u; unfold Arm64Ct.NStop; rw [eC b, hsp b]
  refine ⟨trs, U, fun b => ?_, heq, h w U (fun b => ?_) (fun b => by cases b <;> assumption)
    hlowU (fun b => by cases b <;> assumption)⟩
  · have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b) (U b) (trs b) (rU b)
    show Arm64Ct.RunTo prog (Arm64Ct.NStop Outer (s b)) (T b) (U b) (trs b)
    rw [← eN b]; exact hn
  · rw [← eC b]; exact Arm64Ct.runTo_stop (rU b)

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 Arm64Ct

theorem solution {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by
  apply ChachaPolyCt.Inst.treach_tail_dev <;> assumption

end
