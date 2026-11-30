-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.polynomially_many_errors_can_be_repaired_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:42:38.512242+00:00
-- url     : https://prove2.me/submissions/c457107f-5fea-402e-9e5a-2f162fe4a42a

import Theorems.hex_08.hex_f7.Thm_StudentTeacher976_Adaptivity_sparse_covers_have_length_uniform_advice
import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
import Theorems.hex_0a.hex_6a.Thm_StudentTeacher976_Adaptivity_advised_boolean_truth_table_closure
import Theorems.hex_b0.hex_fc.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_conditional

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceConditionalRepair
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)
theorem repair (i : ℕ) (L : Language) (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hcorrect : ∀ x : Word,x∉C x.length → (x∈L ↔ (f x).headD false=true)) :
    L∈DeltaPoly i := by
  classical
  let E : Language := {x | ¬(x∈L ↔ (f x).headD false=true)}
  have hcover : ∀ x,x∈E → x∈C x.length := by
    intro x hx
    by_contra hn
    exact hx (hcorrect x hn)
  obtain ⟨e,he,hEs⟩ := sparse_covers_have_length_uniform_advice E C c hcount hcover
  have hflip := advised_boolean_truth_table_closure i (fun a _ => !a) f f hf hf
  have h := advised_oracle_function_conditional i e (fun x => [!((f x).headD false)]) f
    (he i) hflip hf
  apply (advice_decision_iff_advised_boolean_function i L).mpr
  refine ⟨fun x => if (e x).headD false then [!((f x).headD false)] else f x,h,?_⟩
  intro x
  have hchar := hEs x
  change (e x).headD false=true ↔ ¬(x∈L ↔ (f x).headD false=true) at hchar
  change x∈L ↔ (if (e x).headD false then [!((f x).headD false)] else f x).headD false=true
  cases hec : (e x).headD false <;> cases hfc : (f x).headD false <;>
    simp only [hec,hfc,List.headD_cons,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte] at hchar ⊢ <;> tauto
end StudentTeacher976.Adaptivity.AdviceConditionalRepair
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (f : Word → Word) (hf : InFPAdvice i f)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hcorrect : ∀ x : Word,x∉C x.length → (x∈L ↔ (f x).headD false=true)) :
    L∈DeltaPoly i := AdviceConditionalRepair.repair i L f hf C c hcount hcorrect
end
