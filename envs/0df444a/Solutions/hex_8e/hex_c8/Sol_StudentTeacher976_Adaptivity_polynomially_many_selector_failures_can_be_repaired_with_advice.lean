-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.polynomially_many_selector_failures_can_be_repaired_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:48:07.522026+00:00
-- url     : https://prove2.me/submissions/a71b6eef-fe66-4bc3-80ea-48ac6c26f7ec

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_e2.hex_d9.Thm_StudentTeacher976_Adaptivity_polynomially_many_word_errors_can_be_repaired_with_advice
import Theorems.hex_a2.hex_a3.Thm_StudentTeacher976_Adaptivity_uniform_advised_word_output_polynomial_bound

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SelectorExceptionRepair
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem repair (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length)
    (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ) (hcount : ∀ n,(C n).length≤c.eval n)
    (hcorrect : ∀ x,x∉C x.length → R x (f x)) :
    ∃ g : Word → Word,InFPAdvice i g ∧ ∀ x,R x (g x) := by
  classical
  let w := fun x => Classical.choose (htotal x)
  have hw (x : Word) : R x (w x) ∧ (w x).length≤b.eval x.length := Classical.choose_spec (htotal x)
  let g := fun x => if x∈C x.length then w x else f x
  obtain ⟨A,hA⟩ := uniform_advised_word_output_polynomial_bound hf
  have hbound (x : Word) : (g x).length≤(b+A).eval x.length := by
    rw [Polynomial.eval_add]
    by_cases hx : x∈C x.length
    · exact (show (g x).length≤b.eval x.length by simpa only [g,if_pos hx] using (hw x).2).trans
        (Nat.le_add_right _ _)
    · exact (show (g x).length≤A.eval x.length by simpa only [g,if_neg hx] using hA x).trans
        (Nat.le_add_left _ _)
  have hagree (x : Word) (hx : x∉C x.length) : g x=f x := if_neg hx
  have hg := polynomially_many_word_errors_can_be_repaired_with_advice i f g hf C c (b+A)
    hcount hbound hagree
  refine ⟨g,hg,?_⟩
  intro x
  by_cases hx : x∈C x.length
  · simpa only [g,if_pos hx] using (hw x).1
  · simpa only [g,if_neg hx] using hcorrect x hx
end StudentTeacher976.Adaptivity.SelectorExceptionRepair
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length)
    (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ) (hcount : ∀ n,(C n).length≤c.eval n)
    (hcorrect : ∀ x,x∉C x.length → R x (f x)) :
    ∃ g : Word → Word,InFPAdvice i g ∧ ∀ x,R x (g x) := SelectorExceptionRepair.repair i R b htotal f hf C c hcount hcorrect
end
