-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.reachable_oracle_advice_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:34:50.179078+00:00
-- url     : https://prove2.me/submissions/e4c70c98-5bc6-41b9-a485-26ba7fc6afa3

import Theorems.hex_3d.hex_10.Thm_StudentTeacher976_Adaptivity_clocked_oracle_advice_simulation
import Theorems.hex_45.hex_c6.Thm_StudentTeacher976_Adaptivity_oracle_run_invariance_on_actual_queries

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
  obtain ⟨hcfg,hres,hout,hspace⟩ := oracle_run_invariance_on_actual_queries
    M O J x (p.eval x.length) (hqueries x hx) (p.eval x.length) le_rfl
  exact ⟨congrArg (fun b : Option Bool => [b.getD false]) hres,hout⟩
end
