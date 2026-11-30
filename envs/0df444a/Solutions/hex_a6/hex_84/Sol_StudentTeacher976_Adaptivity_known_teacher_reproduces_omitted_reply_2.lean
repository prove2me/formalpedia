-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.known_teacher_reproduces_omitted_reply
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:22:24.851151+00:00
-- url     : https://prove2.me/submissions/de6c9c4d-dc1b-4620-82f8-1925da7e7bed

import Theorems.hex_27.hex_2f.Thm_StudentTeacher976_Adaptivity_known_teacher_choice_specification
import Theorems.hex_94.hex_26.Thm_StudentTeacher976_Adaptivity_fixed_teacher_choice_specification
import Theorems.hex_6a.hex_65.Thm_StudentTeacher976_Adaptivity_least_witness_lexicographic_specification

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.KnownTeacherAgreementViaChoice
open AdviceSemantic (knownTeacher)
theorem agreement {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit : Word → Word)
    (batch : List (List Word)) (z : TupleReply)
    (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a))
    (hreply : teacher W X batch = some z) (homit : X.getD z.1 [] ≠ x) :
    knownTeacher W X x wit batch = some z := by
  obtain ⟨j,w,hj,hpos,hunc,hmin,hw,hz⟩ :=
    (fixed_teacher_choice_specification W X batch).2 z |>.mp hreply
  have hne : X.getD j []≠x := by simpa only [hz] using homit
  have hm : X.getD j []∈X := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  have hwe : w=wit (X.getD j []) := Option.some.inj (hw.symm.trans (hknown _ hm hne))
  apply ((known_teacher_choice_specification W X x wit batch).2 z).mpr
  refine ⟨j,hj,hne,hunc,?_,?_⟩
  · intro h hh hneq
    have hlt : h<X.length := Nat.lt_trans hh hj
    have hmem : X.getD h []∈X := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem _
    have hvalid := ((least_witness_lexicographic_specification W _).2 _).mp (hknown _ hmem hneq) |>.1
    exact hmin h hh ⟨_,hvalid⟩
  · simpa only [hwe] using hz
end StudentTeacher976.Adaptivity.KnownTeacherAgreementViaChoice
end

section
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceSemantic (knownTeacher)
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit : Word → Word)
    (batch : List (List Word)) (z : TupleReply)
    (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a))
    (hreply : teacher W X batch = some z) (homit : X.getD z.1 [] ≠ x) :
    knownTeacher W X x wit batch = some z  := KnownTeacherAgreementViaChoice.agreement W X x wit batch z hknown hreply homit
end
