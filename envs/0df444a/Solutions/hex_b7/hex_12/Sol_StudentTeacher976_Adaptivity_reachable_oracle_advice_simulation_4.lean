-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:53:08.425931+00:00
-- url     : https://prove2.me/submissions/605af4dc-a382-42f6-9ffe-313be3658deb

import Theorems.hex_3d.hex_10.Thm_StudentTeacher976_Adaptivity_clocked_oracle_advice_simulation
import Theorems.hex_63.hex_bd.Thm_StudentTeacher976_Adaptivity_finite_actual_query_restriction

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (O : Oracle) (F : Word → Word) (hF : InFPAdvice i F)
    (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (hqueries : ∀ (x : Word),x∈A → ∀ (t : ℕ),t < p.eval x.length →
      let c := M.runCfg O x t
      c.state=3 → (F (OTM.readBits c.query c.qhi)).headD false=O (OTM.readBits c.query c.qhi)) :
    ∃ D G : Word → Word,InFPAdvice i D ∧ InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by
  let J : Oracle := fun q => (F q).headD false
  obtain ⟨hdecision,houtput⟩ := clocked_oracle_advice_simulation i J F hF (fun _ => rfl) M p
  refine ⟨(fun x : Word => [(M.result J x (p.eval x.length)).getD false]),
    (fun x : Word => M.output J x (p.eval x.length)),hdecision,houtput,?_⟩
  intro x hx
  obtain ⟨Q,hcount,hmem,hwidth,hbits,hstable⟩ := finite_actual_query_restriction M O x (p.eval x.length)
  have hagree : ∀ q∈Q,J q = O q := by
    intro q hq
    obtain ⟨t,ht,hstate,he⟩ := (hmem q).mp hq
    rw [he]
    exact hqueries x hx t ht hstate
  have hcfg := hstable J hagree (p.eval x.length) le_rfl
  constructor
  · simp only [OTM.result,hcfg]
  · simp only [OTM.output,hcfg]
end
