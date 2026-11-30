-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:12:39.065939+00:00
-- url     : https://prove2.me/submissions/004733e7-4fc8-4e98-b7ff-bbf4beff79ef

import Theorems.hex_3d.hex_10.Thm_StudentTeacher976_Adaptivity_clocked_oracle_advice_simulation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ReachableOracleSimulation
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

theorem step_agreement (M : OTM) (O O' : Oracle) (c : M.Cfg)
    (h : c.state=3 → O' (OTM.readBits c.query c.qhi)=O (OTM.readBits c.query c.qhi)) :
    M.step O' c=M.step O c := by
  by_cases hh : c.state=1 ∨ c.state=2
  · simp only [OTM.step,if_pos hh]
  · by_cases hq : c.state=3
    · simp only [OTM.step,if_neg hh,if_pos hq,h hq]
    · simp only [OTM.step,if_neg hh,if_neg hq]

theorem run_agreement (M : OTM) (O O' : Oracle) (x : Word) (T : ℕ)
    (hqueries : ∀ t,t < T →
      let c := M.runCfg O x t
      c.state=3 → O' (OTM.readBits c.query c.qhi)=O (OTM.readBits c.query c.qhi))
    (t : ℕ) (ht : t ≤ T) : M.runCfg O' x t=M.runCfg O x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [OTM.runCfg,Function.iterate_succ_apply']
    change M.step O' (M.runCfg O' x t)=M.step O (M.runCfg O x t)
    rw [ih (by omega)]
    exact step_agreement M O O' _ (hqueries t (by omega))

theorem simulate_on_domain (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (OTM.readBits c.query c.qhi)).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by
  let O' : Oracle := fun q => (F q).headD false
  obtain ⟨hdecision,houtput⟩ := clocked_oracle_advice_simulation i O' F hF (fun _ => rfl) M p
  refine ⟨(fun x : Word => [(M.result O' x (p.eval x.length)).getD false]),
    (fun x : Word => M.output O' x (p.eval x.length)),hdecision,houtput,?_⟩
  intro x hx
  have hcfg : M.runCfg O' x (p.eval x.length)=M.runCfg O x (p.eval x.length) :=
    run_agreement M O O' x _ (hqueries x hx) _ le_rfl
  constructor
  · simp only [OTM.result,hcfg]
  · simp only [OTM.output,hcfg]
end StudentTeacher976.Adaptivity.ReachableOracleSimulation
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (OTM.readBits c.query c.qhi)).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := ReachableOracleSimulation.simulate_on_domain i O F hF M p A hqueries
end
