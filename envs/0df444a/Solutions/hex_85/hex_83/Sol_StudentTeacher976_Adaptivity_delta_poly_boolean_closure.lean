-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.delta_poly_boolean_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T11:58:18.21921+00:00
-- url     : https://prove2.me/submissions/b9c33d99-5dd5-4436-ba7f-c3ee65c036be

import Theorems.hex_00.hex_fc.Thm_StudentTeacher976_Adaptivity_advice_decision_iff_advised_boolean_function
import Theorems.hex_0a.hex_6a.Thm_StudentTeacher976_Adaptivity_advised_boolean_truth_table_closure

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceLanguageBoolean
open QAdvFew.PoQOracle
theorem closure (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    Lᶜ∈DeltaPoly i ∧ (L∩K)∈DeltaPoly i ∧ (L∪K)∈DeltaPoly i := by
  obtain ⟨F,hF,hFs⟩ := (advice_decision_iff_advised_boolean_function i L).mp hL
  obtain ⟨G,hG,hGs⟩ := (advice_decision_iff_advised_boolean_function i K).mp hK
  constructor
  · apply (advice_decision_iff_advised_boolean_function i _).mpr
    refine ⟨fun x => [!((F x).headD false)],advised_boolean_truth_table_closure i (fun a _ => !a) F F hF hF,?_⟩
    intro x
    change (¬ (x∈L)) ↔ (!((F x).headD false))=true
    rw [hFs x]
    cases (F x).headD false <;> decide
  · constructor
    · apply (advice_decision_iff_advised_boolean_function i _).mpr
      refine ⟨fun x => [((F x).headD false && (G x).headD false)],
        advised_boolean_truth_table_closure i (fun a b => a && b) F G hF hG,?_⟩
      intro x
      change (x∈L ∧ x∈K) ↔ ((F x).headD false && (G x).headD false)=true
      rw [hFs x,hGs x]
      cases (F x).headD false <;> cases (G x).headD false <;> decide
    · apply (advice_decision_iff_advised_boolean_function i _).mpr
      refine ⟨fun x => [((F x).headD false || (G x).headD false)],
        advised_boolean_truth_table_closure i (fun a b => a || b) F G hF hG,?_⟩
      intro x
      change (x∈L ∨ x∈K) ↔ ((F x).headD false || (G x).headD false)=true
      rw [hFs x,hGs x]
      cases (F x).headD false <;> cases (G x).headD false <;> decide
end StudentTeacher976.Adaptivity.AdviceLanguageBoolean
end

section
open StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L K : Language) (hL : L∈DeltaPoly i) (hK : K∈DeltaPoly i) :
    Lᶜ∈DeltaPoly i ∧ (L∩K)∈DeltaPoly i ∧ (L∪K)∈DeltaPoly i := AdviceLanguageBoolean.closure i L K hL hK
end
