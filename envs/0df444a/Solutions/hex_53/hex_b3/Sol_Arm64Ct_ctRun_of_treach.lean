-- Prove2me | solution 1 for Arm64Ct.ctRun_of_treach
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:50:03.528084+00:00
-- url     : https://prove2.me/submissions/93c71323-e3cd-423d-9fb1-bcfab72a7c40

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_90.hex_10.Thm_Arm64Ct_reaches_of_runTo_kernel
import Theorems.hex_05.hex_9e.Thm_Arm64Ct_runTo_det_kernel

section
section
namespace Arm64Ct.PartC

open Arm64 Arm64Ct

/-- `CtRun` from lockstep reachability of every admissible pair (under a deterministic kernel one
run of each entry state is every run). -/
theorem ctRun_of_treach (k : State → State) {Loaded : State → Prop} {entry : BitVec 64}
    {stop : State → State → Prop} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ stop (s b) (s b)) → (∀ b, Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => stop (s b)) s (fun S' =>
        Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          Post p w (s false) (S' false) ∧ Post p w (s true) (S' true))) :
    CtRun Loaded (kernelProgram k) entry stop Pre secIn secOut Post := by
  intro p s₁ s₂ hpc hrun hl1 hl2 hns1 hns2 hp1 hp2 hlow
  obtain ⟨_, _, _, _, _, _, _, _, epc, _, _, _, _, est, _⟩ := id hlow
  obtain ⟨tr, S', hr, he, hq⟩ := H p (fun b => cond b s₂ s₁)
    (by intro b; cases b
        · exact hpc
        · exact epc ▸ hpc)
    (by intro b; cases b
        · exact hrun
        · exact est ▸ hrun)
    (by intro b; cases b <;> assumption)
    (by intro b; cases b <;> assumption)
    (by intro b; cases b <;> assumption)
    hlow
  refine ⟨Arm64Ct.reaches_of_runTo_kernel k (hr false) [], ?_⟩
  intro t₁ t₂ a₁ a₂ q1 q2
  obtain ⟨e1, e2⟩ := Arm64Ct.runTo_det_kernel k (hr false) q1
  obtain ⟨e3, e4⟩ := Arm64Ct.runTo_det_kernel k (hr true) q2
  subst e1 e2 e3 e4
  exact ⟨he, hq⟩

end Arm64Ct.PartC

end
end

section
section
namespace Arm64Ct.DevC

theorem ctRun_of_treach_dev : type_of% @Arm64Ct.PartC.ctRun_of_treach := @Arm64Ct.PartC.ctRun_of_treach

end Arm64Ct.DevC

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (k : State → State) {Loaded : State → Prop} {entry : BitVec 64}
    {stop : State → State → Prop} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ stop (s b) (s b)) → (∀ b, Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => stop (s b)) s (fun S' =>
        Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          Post p w (s false) (S' false) ∧ Post p w (s true) (S' true))) :
    CtRun Loaded (kernelProgram k) entry stop Pre secIn secOut Post := by
  apply Arm64Ct.DevC.ctRun_of_treach_dev <;> assumption

end
