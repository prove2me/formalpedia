-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_advised_word_output_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:59:36.640714+00:00
-- url     : https://prove2.me/submissions/8d7afd1b-ff07-4d2d-b94b-50f3297b4748

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedOutputBounds
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

private theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

private theorem tuple_cons_length (a : Word) (l : List Word) :
    (tup (a::l)).length=2*a.length+2+(tup l).length := by
  have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
  rw [he]
  simp only [List.length_append,List.length_cons,List.length_nil]
  have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
  rw [hh]

/-- The output bound includes the inherited length-uniform advice. -/
theorem bound {i : ℕ} {F : Word → Word} (hF : InFPAdvice i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := by
  obtain ⟨G,b,a,hG,hb,hs⟩ := hF
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound hG
  refine ⟨p.comp (2*Polynomial.X+2*b+4),?_⟩
  intro x
  rw [←hs x,Polynomial.eval_comp]
  apply (hp _).trans
  apply eval_mono
  rw [tuple_cons_length,tuple_cons_length]
  change 2*x.length+2+(2*(a x.length).length+2+0) ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have h := hb x.length
  omega

end StudentTeacher976.Adaptivity.AdvisedOutputBounds
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution {i : ℕ} {F : Word → Word} (hF : InFPAdvice i F) :
    ∃ B : Polynomial ℕ, ∀ x, (F x).length ≤ B.eval x.length := AdvisedOutputBounds.bound hF
end
