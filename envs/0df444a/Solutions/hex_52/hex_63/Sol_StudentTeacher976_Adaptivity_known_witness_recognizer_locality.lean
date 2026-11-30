-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.known_witness_recognizer_locality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:27:58.354155+00:00
-- url     : https://prove2.me/submissions/e2501ce8-3b19-4788-b150-a2fbf48f4d91

import Theorems.hex_27.hex_2f.Thm_StudentTeacher976_Adaptivity_known_teacher_choice_specification

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RecognizerWitnessLocality
open AdviceSemantic (knownTeacher)
open AdviceRecognizer (recognizes HasWitness)
private theorem teacher_locality {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit0 wit1 : Word → Word)
    (h : ∀ a∈X,a≠x → wit0 a=wit1 a) (B : List (List Word)) :
    knownTeacher W X x wit0 B=knownTeacher W X x wit1 B := by
  have h0 := known_teacher_choice_specification W X x wit0 B
  have h1 := known_teacher_choice_specification W X x wit1 B
  cases ht : knownTeacher W X x wit0 B with
  | none => exact ((h1.1).mpr (h0.1.mp ht)).symm
  | some z =>
    obtain ⟨j,hj,hne,hunc,hmin,hz⟩ := (h0.2 z).mp ht
    have hm : X.getD j []∈X := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    apply Eq.symm
    apply (h1.2 z).mpr
    refine ⟨j,hj,hne,hunc,hmin,?_⟩
    simpa only [h _ hm hne] using hz

theorem locality {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit0 wit1 : Word → Word)
    (h : ∀ a∈X,a≠x → wit0 a=wit1 a)
    (budget t : ℕ) (Z : List TupleReply) :
    recognizes W f q X x wit0 budget t Z=recognizes W f q X x wit1 budget t Z := by
  classical
  induction budget generalizing t Z with
  | zero => rfl
  | succ budget ih =>
    let G := normalize W f X t (Z.map fun z => List.replicate q z)
    change (if HasWitness W X x G then true else match knownTeacher W X x wit0 G with
      | none => false
      | some z => recognizes W f q X x wit0 budget (t+1) (Z++[z])) =
      (if HasWitness W X x G then true else match knownTeacher W X x wit1 G with
      | none => false
      | some z => recognizes W f q X x wit1 budget (t+1) (Z++[z]))
    by_cases hw : HasWitness W X x G
    · rw [if_pos hw,if_pos hw]
    · rw [if_neg hw,if_neg hw,teacher_locality W X x wit0 wit1 h G]
      cases ht : knownTeacher W X x wit1 G with
      | none => rfl
      | some z => exact ih (t+1) (Z++[z])
end StudentTeacher976.Adaptivity.RecognizerWitnessLocality
end

section
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceRecognizer (recognizes)
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit0 wit1 : Word → Word)
    (h : ∀ a∈X,a≠x → wit0 a=wit1 a)
    (budget t : ℕ) (Z : List TupleReply) :
    recognizes W f q X x wit0 budget t Z=recognizes W f q X x wit1 budget t Z := RecognizerWitnessLocality.locality W f q X x wit0 wit1 h budget t Z
end
