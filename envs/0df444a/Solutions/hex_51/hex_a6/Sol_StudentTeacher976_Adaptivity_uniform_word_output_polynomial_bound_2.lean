-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.uniform_word_output_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:48:30.040186+00:00
-- url     : https://prove2.me/submissions/1838de67-2beb-49d3-9ed1-f958760e8b09

import Theorems.hex_af.hex_6c.Thm_StudentTeacher976_Adaptivity_oracle_machine_output_length_bound

set_option autoImplicit false

section
set_option autoImplicit false
namespace QAdvFew.PoQOracle.OTM
theorem output_length_upper (M : OTM) (O : Oracle) (x : List Bool) (t : ℕ) :
    (M.output O x t).length ≤ x.length + t + 1 := StudentTeacher976.Adaptivity.oracle_machine_output_length_bound M O x t
end QAdvFew.PoQOracle.OTM
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle


theorem InFP.polynomial_output_bound {i : ℕ} {F : Word → Word} (hF : InFP i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := by
  obtain ⟨O, M, clock, hO, hclock⟩ := hF
  refine ⟨Polynomial.X + clock + 1, ?_⟩
  intro x
  rw [← (hclock x).2]
  simpa using M.output_length_upper O x (clock.eval x.length)

end StudentTeacher976.Adaptivity
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {F : Word → Word} (hF : InFP i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := InFP.polynomial_output_bound hF
end
