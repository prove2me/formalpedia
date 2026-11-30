-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.normalized_teacher_response_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:17:56.116309+00:00
-- url     : https://prove2.me/submissions/f6825349-6dda-487b-8a65-b4267a78391b

import Theorems.hex_94.hex_26.Thm_StudentTeacher976_Adaptivity_fixed_teacher_choice_specification
import Theorems.hex_be.hex_84.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_coverage

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizedTeacherFromChoiceSpec
private theorem coverage_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B C : List (List Word))
    (hc : ∀ j<X.length,(∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ↔
      ∃ Y∈C,ValidWitness W (X.getD j []) (Y.getD j [])) : teacher W X B=teacher W X C := by
  have hB := fixed_teacher_choice_specification W X B
  have hC := fixed_teacher_choice_specification W X C
  cases hb : teacher W X B with
  | none =>
    cases hd : teacher W X C with
    | none => rfl
    | some z =>
      obtain ⟨j,w,hj,hpos,hunc,hmin,hw,hz⟩ := (hC.2 z).mp hd
      have hcover := (hB.1.mp hb) j hj hpos
      exact False.elim (hunc ((hc j hj).mp hcover))
  | some z =>
    obtain ⟨j,w,hj,hpos,hunc,hmin,hw,hz⟩ := (hB.2 z).mp hb
    cases hd : teacher W X C with
    | none =>
      have hcover := (hC.1.mp hd) j hj hpos
      exact False.elim (hunc ((hc j hj).mpr hcover))
    | some z' =>
      obtain ⟨k,v,hk,hpos',hunc',hmin',hv,hz'⟩ := (hC.2 z').mp hd
      have hjk : j≤k := by
        by_contra hn
        have hlt : k<j := by omega
        exact hunc' ((hc k hk).mp (hmin k hlt hpos'))
      have hkj : k≤j := by
        by_contra hn
        have hlt : j<k := by omega
        exact hunc ((hc j hj).mpr (hmin' j hlt hpos))
      have hke : k=j := le_antisymm hkj hjk
      subst k
      have hwe : w=v := Option.some.inj (hw.symm.trans hv)
      subst v
      exact congrArg some (hz.trans hz'.symm)
theorem singleton {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ V∈f X t H,V.length=X.length)
    (Y : List Word) (hY : Y∈normalize W f X t H) :
    teacher W X (normalize W f X t H)=teacher W X [Y] := by
  apply coverage_eq W X (normalize W f X t H) [Y]
  intro j hj
  constructor
  · intro hv
    refine ⟨Y,by simp,?_⟩
    exact (normalization_synchronizes_witness_coverage W f X t H hshape j hj Y hY).mpr hv
  · rintro ⟨V,hV,hv⟩
    have he : V=Y := by simpa using hV
    subst V
    exact ⟨Y,hY,hv⟩
end StudentTeacher976.Adaptivity.NormalizedTeacherFromChoiceSpec
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hshape : ∀ V∈f X t H,V.length=X.length)
    (Y : List Word) (hY : Y∈normalize W f X t H) :
    teacher W X (normalize W f X t H)=teacher W X [Y]  := NormalizedTeacherFromChoiceSpec.singleton W f X t H hshape Y hY
end
