-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.known_teacher_reproduces_omitted_reply
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:41.091948+00:00
-- url     : https://prove2.me/submissions/21bab527-bb81-4fd7-add1-59fffca9cf97

import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.KnownTeacherAgreementKernel
open AdviceSemantic (knownTeacher)
theorem words_spec (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w =>
      cases b <;> simp [wordsOfLength, ih]

theorem leastWitness_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {x : Word} (hx : ∃ y, ValidWitness W x y) :
    ∃ y, leastWitness W x = some y ∧ ValidWitness W x y := by
  classical
  obtain ⟨y, hylen, hy⟩ := hx
  have hex : ∃ y ∈ wordsOfLength (W.length.eval x.length), W.test x y :=
    ⟨y, (words_spec _ _).mpr hylen, hy⟩
  have hn : (leastWitness W x).isSome := by
    simpa [leastWitness, List.find?_isSome] using hex
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
  refine ⟨z, hz, ?_⟩
  have hmem := List.mem_of_find?_eq_some (show _ = some z from hz)
  have htest := List.find?_some (show _ = some z from hz)
  exact ⟨(words_spec _ _).mp hmem, of_decide_eq_true htest⟩

theorem find_narrow {α : Type} (l : List α) (p q : α → Bool) {a : α}
     (h : l.find? p = some a) (ha : q a = true) : l.find? (fun b => p b && q b) = some a := by
   induction l with
   | nil => simp at h
   | cons b l ih =>
     by_cases hb : p b = true
     · have he : b=a := by simpa [List.find?_cons,hb] using h
       subst b
       simp [List.find?_cons,hb,ha]
     · have hh : l.find? p = some a := by simpa [List.find?_cons,hb] using h
       simpa [List.find?_cons,hb] using ih hh

noncomputable def cutTeacher {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) : Option TupleReply := by
   classical
   exact ((List.range X.length).find? fun j => decide
     ((∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)).bind fun j =>
       (leastWitness W (X.getD j [])).map fun z =>
         (j,(List.range X.length).map fun h =>
           if h=j then z else List.replicate (W.length.eval (X.getD h []).length) false)

theorem cutTeacher_some {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) (z : TupleReply)
     (h : teacher W X batch = some z) (hx : X.getD z.1 [] ≠ x) :
     cutTeacher W X x batch = some z := by
   classical
   unfold teacher at h
   unfold cutTeacher
   obtain ⟨j,hj,hr⟩ := Option.bind_eq_some_iff.mp h
   have hjp : (∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
     simpa using List.find?_some hj
   obtain ⟨w,hw,hvalid⟩ := leastWitness_spec W hjp.1
   simp only [hw,Option.map_some,Option.some.injEq] at hr
   subst z
   rw [find_narrow _ _ _ hj (by simpa using hx)]
   simp only [Option.bind_some,hw,Option.map_some]

theorem leastWitness_some_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (a w : Word) (h : leastWitness W a = some w) : ValidWitness W a w := by
   classical
   have hm := List.mem_of_find?_eq_some (show _ = some w from h)
   have hp := List.find?_some (show _ = some w from h)
   exact ⟨(words_spec _ _).mp hm,of_decide_eq_true hp⟩

theorem knownTeacher_eq_cut {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit : Word → Word) (batch : List (List Word))
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) :
     knownTeacher W X x wit batch = cutTeacher W X x batch := by
   classical
   have hpred : (List.range X.length).find? (fun j => decide
       (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) =
       (List.range X.length).find? (fun j => decide
       ((∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)) := by
     apply List.find?_congr
     intro j hj
     have hjl : j < X.length := List.mem_range.mp hj
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
     by_cases he : X.getD j [] = x
     · simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.and_false,and_false,false_and]
     · have hv := leastWitness_some_valid W _ _ (hknown _ hm he)
       have hp : ∃ z, ValidWitness W (X.getD j []) z := ⟨_,hv⟩
       simp only [he,hp,not_false_eq_true,decide_true,true_and,Bool.and_true,ne_eq]
   unfold knownTeacher cutTeacher
   rw [hpred]
   cases hh : (List.range X.length).find? (fun j => decide
       ((∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)) with
   | none => rfl
   | some j =>
     have hjl : j < X.length := List.mem_range.mp (List.mem_of_find?_eq_some hh)
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
     have hn : X.getD j [] ≠ x := by
       have hb := List.find?_some hh
       exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2
     simp only [Option.map_some,Option.bind_some,hknown _ hm hn]

end StudentTeacher976.Adaptivity.KnownTeacherAgreementKernel
end

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
open StudentTeacher976.Adaptivity.AdviceSemantic (knownTeacher)

theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (x : Word) (wit : Word → Word)
    (batch : List (List Word)) (z : TupleReply)
    (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a))
    (hreply : teacher W X batch = some z) (homit : X.getD z.1 [] ≠ x) :
    knownTeacher W X x wit batch = some z := by
  rw [KnownTeacherAgreementKernel.knownTeacher_eq_cut W X x wit batch hknown]
  exact KnownTeacherAgreementKernel.cutTeacher_some W X x batch z hreply homit
end
