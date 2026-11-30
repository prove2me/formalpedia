-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advice_decision_symmetric_difference
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:58:19.566542+00:00
-- url     : https://prove2.me/submissions/f27bc240-5b5d-4acd-b999-84a720d5e1aa

import Theorems.hex_85.hex_83.Thm_StudentTeacher976_Adaptivity_delta_poly_boolean_closure

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSymmetricViaBoolean

theorem closure (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    ((L \ K) ∪ (K \ L))∈DeltaPoly i := by
  classical
  obtain ⟨hcomp,hcap,hunion⟩ := delta_poly_boolean_closure i L K hL hK
  have hnotcap : (L∩K)ᶜ∈DeltaPoly i :=
    (delta_poly_boolean_closure i (L∩K) (L∩K) hcap hcap).1
  have h := (delta_poly_boolean_closure i (L∪K) (L∩K)ᶜ hunion hnotcap).2.1
  have heq : (L \ K) ∪ (K \ L) = (L∪K) ∩ (L∩K)ᶜ := by
    ext x
    change ((x∈L ∧ x∉K) ∨ (x∈K ∧ x∉L)) ↔
      ((x∈L ∨ x∈K) ∧ ¬(x∈L ∧ x∈K))
    tauto
  rw [heq]
  exact h
end StudentTeacher976.Adaptivity.AdviceSymmetricViaBoolean
end

section
open StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    ((L \ K) ∪ (K \ L))∈DeltaPoly i := AdviceSymmetricViaBoolean.closure i L K hL hK
end
