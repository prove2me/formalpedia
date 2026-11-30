-- Prove2me | solution 7 for StudentTeacher976.Adaptivity.polynomially_many_errors_can_be_repaired_with_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:48:09.090404+00:00
-- url     : https://prove2.me/submissions/2d6c7528-3ad2-4b19-98c4-a4dfb857dd87

import Theorems.hex_8e.hex_c8.Thm_StudentTeacher976_Adaptivity_polynomially_many_selector_failures_can_be_repaired_with_advice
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
  let R : SearchRelation := fun x y => x∈L ↔ y.headD false=true
  have htotal (x : Word) : ∃ y,R x y ∧ y.length≤(1 : Polynomial ℕ).eval x.length := by
    by_cases hx : x∈L
    · exact ⟨[true],by simp [R,hx],by simp⟩
    · exact ⟨[false],by simp [R,hx],by simp⟩
  obtain ⟨F,hF,hFs⟩ := polynomially_many_selector_failures_can_be_repaired_with_advice i R 1
    htotal f hf C c hcount hcorrect
  exact (advice_decision_iff_advised_boolean_function i L).mpr ⟨F,hF,hFs⟩
end
