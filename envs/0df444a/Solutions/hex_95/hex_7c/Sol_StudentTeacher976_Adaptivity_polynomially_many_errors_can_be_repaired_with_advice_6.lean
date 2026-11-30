-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.polynomially_many_errors_can_be_repaired_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:45:00.412048+00:00
-- url     : https://prove2.me/submissions/e1ee10b5-5f72-4d63-a2ee-d0ada615acc3

import Theorems.hex_e2.hex_d9.Thm_StudentTeacher976_Adaptivity_polynomially_many_word_errors_can_be_repaired_with_advice
import Theorems.hex_0a.hex_6a.Thm_StudentTeacher976_Adaptivity_advised_boolean_truth_table_closure
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hcorrect : ∀ x : Word,x∉C x.length → (x∈L ↔ (f x).headD false=true)) :
    L∈DeltaPoly i  := by
  classical
  let fc := fun x => [(f x).headD false]
  let g : Word → Word := fun x => if x∈L then [true] else [false]
  have hfc : InFPAdvice i fc := advised_boolean_truth_table_closure i (fun a _ => a) f f hf hf
  have hb (x : Word) : (g x).length≤(1 : Polynomial ℕ).eval x.length := by
    by_cases hx : x∈L <;> simp [g,hx]
  have hgood (x : Word) (hn : x∉C x.length) : g x=fc x := by
    have hh := hcorrect x hn
    by_cases hx : x∈L
    · have hbit := hh.mp hx
      simp only [g,if_pos hx,fc,hbit]
    · have hbit : (f x).headD false=false := by
        cases hfbit : (f x).headD false with
        | false => rfl
        | true => exact False.elim (hx (hh.mpr hfbit))
      simp only [g,if_neg hx,fc,hbit]
  have hg := polynomially_many_word_errors_can_be_repaired_with_advice i fc g hfc C c 1 hcount hb hgood
  apply (advice_decision_iff_advised_boolean_function i L).mpr
  refine ⟨g,hg,?_⟩
  intro x
  by_cases hx : x∈L <;> simp [g,hx]
end
