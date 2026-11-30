-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.normalized_teacher_response_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:36:25.832345+00:00
-- url     : https://prove2.me/submissions/6ca8ec04-3d4a-4892-832e-d61a27aad2e4

import Theorems.hex_be.hex_84.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_coverage
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizedTeacherCompression

theorem response {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ V∈f X t H,V.length=X.length)
    (Y : List Word) (hY : Y∈normalize W f X t H) :
    teacher W X (normalize W f X t H)=teacher W X [Y] := by
  classical
  have hfind : ((List.range X.length).find? fun j => decide
      ((∃ z,ValidWitness W (X.getD j []) z) ∧
        ¬∃ V∈normalize W f X t H,ValidWitness W (X.getD j []) (V.getD j []))) =
    ((List.range X.length).find? fun j => decide
      ((∃ z,ValidWitness W (X.getD j []) z) ∧
        ¬∃ V∈[Y],ValidWitness W (X.getD j []) (V.getD j []))) := by
    apply List.find?_congr
    intro j hj
    have hc := normalization_synchronizes_witness_coverage W f X t H hshape j
      (List.mem_range.mp hj) Y hY
    simp only [List.mem_singleton,exists_eq_left]
    exact decide_eq_decide.mpr (and_congr Iff.rfl (not_congr hc.symm))
  unfold teacher
  rw [hfind]
end StudentTeacher976.Adaptivity.NormalizedTeacherCompression
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ V∈f X t H,V.length=X.length)
    (Y : List Word) (hY : Y∈normalize W f X t H) :
    teacher W X (normalize W f X t H)=teacher W X [Y] := NormalizedTeacherCompression.response W f X t H hshape Y hY
end
