-- Prove2me | solution 7 for StudentTeacher976.Adaptivity.known_witness_simulation_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:18:14.923981+00:00
-- url     : https://prove2.me/submissions/580cd4ca-6e9c-4b46-97f1-9f94ce99c979

import Theorems.hex_2d.hex_a2.Thm_StudentTeacher976_Adaptivity_known_witness_simulation_complete_of_short_trace
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (hX : TupleShape n k X) (hx : x ∈ X) (hpos : ∃ w, ValidWitness W x w)
     (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q (normalize W f))
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x)
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) :
     recognizes W f q X x wit k 0 []=true := by
  exact known_witness_simulation_complete_of_short_trace W f q X x wit k hx hpos
    (fixed_teacher_trace_short W f n k q X hX hshape hwin) havoid hknown
end
