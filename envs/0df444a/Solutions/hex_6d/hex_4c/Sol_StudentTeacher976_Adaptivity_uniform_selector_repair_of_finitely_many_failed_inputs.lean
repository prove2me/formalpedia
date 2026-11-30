-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_selector_repair_of_finitely_many_failed_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:45:10.296473+00:00
-- url     : https://prove2.me/submissions/425a1036-5a68-4512-a7a1-b2e12bf443a8

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_e7.hex_b9.Thm_StudentTeacher976_Adaptivity_uniform_oracle_finite_word_update

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformFiniteSelectorRepair
open QAdvFew.PoQOracle
theorem repair (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y)
    (f : Word → Word) (hf : InFP i f) (S : Finset Word)
    (hcorrect : ∀ x,x∉S → R x (f x)) :
    ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x) := by
  classical
  let w := fun x => Classical.choose (htotal x)
  have hw (x : Word) : R x (w x) := Classical.choose_spec (htotal x)
  let g := fun x => if x∈S then w x else f x
  refine ⟨g,uniform_oracle_finite_word_update i f w hf S,?_⟩
  intro x
  by_cases hx : x∈S
  · simpa only [g,if_pos hx] using hw x
  · simpa only [g,if_neg hx] using hcorrect x hx
end StudentTeacher976.Adaptivity.UniformFiniteSelectorRepair
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y)
    (f : Word → Word) (hf : InFP i f) (S : Finset Word)
    (hcorrect : ∀ x,x∉S → R x (f x)) :
    ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x) := UniformFiniteSelectorRepair.repair i R htotal f hf S hcorrect
end
