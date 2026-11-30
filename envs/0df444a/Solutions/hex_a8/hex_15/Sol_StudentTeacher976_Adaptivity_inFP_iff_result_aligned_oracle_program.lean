-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.inFP_iff_result_aligned_oracle_program
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:42:46.094895+00:00
-- url     : https://prove2.me/submissions/aef8a471-f929-4874-8336-6719b33ae3c4

import Theorems.hex_44.hex_26.Thm_StudentTeacher976_Adaptivity_clocked_output_result_normalization

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformFunctionProgram
open QAdvFew.PoQOracle

theorem characterization (i : ℕ) (F : Word → Word) :
    InFP i F ↔ ∃ (O : Oracle) (M : OTM) (p : Polynomial ℕ),
      {x : Word | O x=true}∈StudentTeacher976.Adaptivity.Sigma i ∧
      ∀ x,M.result O x (p.eval x.length)=some ((F x).headD false) ∧
        M.output O x (p.eval x.length)=F x := by
  constructor
  · rintro ⟨O,M,p,hO,hM⟩
    obtain ⟨N,q,hN⟩ := clocked_output_result_normalization O M p F (fun x => (hM x).2)
    exact ⟨O,N,q,hO,hN⟩
  · rintro ⟨O,M,p,hO,hM⟩
    refine ⟨O,M,p,hO,?_⟩
    intro x
    exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩
end StudentTeacher976.Adaptivity.UniformFunctionProgram
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (F : Word → Word) :
    InFP i F ↔ ∃ (O : Oracle) (M : OTM) (p : Polynomial ℕ),
      {x : Word | O x=true}∈StudentTeacher976.Adaptivity.Sigma i ∧
      ∀ x,M.result O x (p.eval x.length)=some ((F x).headD false) ∧
        M.output O x (p.eval x.length)=F x := UniformFunctionProgram.characterization i F
end
