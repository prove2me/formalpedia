-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.known_witness_simulation_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:42.020399+00:00
-- url     : https://prove2.me/submissions/fb7cbd3c-571a-4acc-a381-f3414890d3f2

import Theorems.hex_ef.hex_52.Thm_StudentTeacher976_Adaptivity_normalized_terminal_batch_has_solution
import Theorems.hex_c2.hex_9c.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_stabilizes
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
import Theorems.hex_7e.hex_fe.Thm_StudentTeacher976_Adaptivity_teacher_terminal_iff_positive_coverage
import Theorems.hex_a6.hex_84.Thm_StudentTeacher976_Adaptivity_known_teacher_reproduces_omitted_reply

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSemantic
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

theorem teacher_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {n k : ℕ} {X : List Word} (hX : TupleShape n k X)
    {B : List (List Word)} {z : TupleReply} (hz : teacher W X B = some z) :
    ReplyShape W n k z ∧ ∀ Y ∈ B, ¬ TupleTest W X Y z := by
  classical
  unfold teacher at hz
  obtain ⟨j, hj, hrest⟩ := Option.bind_eq_some_iff.mp hz
  have hjprop := List.find?_some hj
  have hjmem := List.mem_of_find?_eq_some hj
  have hjlt : j < X.length := List.mem_range.mp hjmem
  have hjp : (∃ w, ValidWitness W (X.getD j []) w) ∧
      ¬ ∃ Y ∈ B, ValidWitness W (X.getD j []) (Y.getD j []) := by
    simpa using hjprop
  obtain ⟨w, hw, hvalid⟩ := leastWitness_spec W hjp.1
  simp only [hw, Option.map_some, Option.some.injEq] at hrest
  subst z
  have hlen : ∀ j < X.length, (X.getD j []).length = n := by
    intro j hj
    apply hX.2
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  constructor
  · refine ⟨by simpa [hX.1] using hjlt, ?_, ?_⟩
    · simp [TupleShape, hX.1]
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have halt := List.mem_range.mp ha
      by_cases h : a = j
      · subst a
        rw [if_pos rfl]
        exact hvalid.1.trans (congrArg (fun l => W.length.eval l) (hlen j hjlt))
      · simp only [if_neg h, List.length_replicate, hlen a halt]
  · intro Y hY htest
    apply hjp.2
    refine ⟨Y, hY, htest.2.2 hjlt ?_⟩
    simpa [List.getD_map, hjlt] using hvalid

theorem trace_le {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    (fixedTrace W f q X t).length ≤ t := by
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    simp only [fixedTrace]
    split
    · omega
    · split <;> simp_all <;> omega

theorem trace_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q n k : ℕ) (X : List Word) (hX : TupleShape n k X) (t : ℕ) :
    (∀ z ∈ fixedTrace W f q X t, ReplyShape W n k z) ∧
    ∀ s, s < (fixedTrace W f q X t).length →
      teacher W X (normalize W f X s
        (((fixedTrace W f q X t).take s).map fun z => List.replicate q z)) =
        some ((fixedTrace W f q X t).getD s (0, [])) := by
  classical
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    rw [fixedTrace]
    split
    · exact ih
    · rename_i hfull
      have hlen : (fixedTrace W f q X t).length = t := by
        have := trace_le W f q X t
        omega
      split
      · exact ih
      · rename_i z hz
        constructor
        · intro z' hz'
          rcases List.mem_append.mp hz' with h | h
          · exact ih.1 z' h
          · have heq : z' = z := by simpa using h
            subst z'
            exact (teacher_spec W hX hz).1
        · intro s hs
          have hsle : s ≤ t := by simpa [hlen] using hs
          by_cases hst : s < t
          · rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih.2 s (by omega)
          · have heq : s = t := by omega
            subst s
            rw [List.take_append_of_le_length (by omega), List.getD_append_right _ _ _ _ (by omega)]
            have htake : (fixedTrace W f q X t).take t = fixedTrace W f q X t :=
              List.take_of_length_le (by omega)
            rw [htake]
            simpa [hlen] using hz


end StudentTeacher976.Adaptivity.AdviceSemantic
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceRecognizer
 theorem path_complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (P : List TupleReply) (budget t : ℕ) (Z : List TupleReply) (hb : P.length < budget)
     (hpath : ∀ s < P.length, AdviceSemantic.knownTeacher W X x wit
       (normalize W f X (t+s) ((Z++P.take s).map fun z => List.replicate q z)) = some (P.getD s (0,[])))
     (hwin : HasWitness W X x
       (normalize W f X (t+P.length) ((Z++P).map fun z => List.replicate q z))) :
     recognizes W f q X x wit budget t Z=true := by
   classical
   induction P generalizing budget t Z with
   | nil =>
     cases budget with
     | zero => simp at hb
     | succ b =>
       have hw : HasWitness W X x (normalize W f X t (Z.map fun z => List.replicate q z)) := by simpa using hwin
       simp only [recognizes]
       try dsimp only
       rw [if_pos hw]
   | cons z P ih =>
     cases budget with
     | zero => simp at hb
     | succ b =>
       rw [recognizes]
       try dsimp only
       split
       · rfl
       · have hfirst := hpath 0 (by simp)
         simp only [Nat.add_zero,List.take_zero,List.append_nil,List.getD_cons_zero] at hfirst
         rw [hfirst]
         apply ih b (t+1) (Z++[z]) (by simpa using hb)
         · intro s hs
           have hh := hpath (s+1) (by simpa using hs)
           simpa only [List.take_succ_cons,List.getD_cons_succ,List.append_assoc,List.singleton_append,
             Nat.add_assoc,Nat.add_comm 1 s] using hh
         · simpa only [List.length_cons,List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm 1 P.length] using hwin


end StudentTeacher976.Adaptivity.AdviceRecognizer
open StudentTeacher976.Adaptivity StudentTeacher976.Adaptivity.AdviceRecognizer
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (hX : TupleShape n k X) (hx : x ∈ X) (hpos : ∃ w, ValidWitness W x w)
     (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q (normalize W f))
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x)
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) :
     recognizes W f q X x wit k 0 []=true := by
   classical
   obtain ⟨t,ht,hlen,hterm,hstable⟩ := fixed_teacher_trace_stabilizes W f n k q X hX hshape hwin
   let P := fixedTrace W f q X t
   have hPlen : P.length=t := hlen
   have hidx : X.idxOf x < X.length := List.idxOf_lt_length_iff.mpr hx
   have hxj : X.getD (X.idxOf x) []=x := by rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_idxOf hidx
   apply path_complete W f q X x wit P k 0 [] (by omega)
   · intro s hs
     have hteach := (AdviceSemantic.trace_spec W f q n k X hX t).2 s hs
     have hmem : P.getD s (0,[]) ∈ P := by rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem _
     have hax := havoid (P.getD s (0,[])) (by rw [hstable k (Nat.le_of_lt ht)]; exact hmem)
     have hc := known_teacher_reproduces_omitted_reply W X x wit _ _ hknown hteach hax
     simpa only [Nat.zero_add,List.nil_append] using hc
   · have hhistory : TupleHistoryShape W n k q t (P.map fun z => List.replicate q z) := by
       refine ⟨by simpa only [List.length_map] using hPlen,?_⟩
       intro B hB
       obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hB
       refine ⟨by simp,?_⟩
       intro z' hz'
       have he : z'=z := (List.mem_replicate.mp hz').2
       subst z'
       exact (AdviceSemantic.trace_spec W f q n k X hX t).1 z hz
     have hrawshape : ∀ Y ∈ f X t (P.map fun z => List.replicate q z),
         Y.length=X.length ∧ ∀ j < X.length,
           (Y.getD j []).length=W.length.eval (X.getD j []).length := by
       intro Y hY
       have hs := ((hshape.1 X t _ hX ht hhistory).2 Y hY)
       refine ⟨hs.1.trans hX.1.symm,?_⟩
       intro j hj
       have hjY : j < Y.length := by rw [hs.1,← hX.1]; exact hj
       have hmY : Y.getD j [] ∈ Y := by
         rw [List.getD_eq_getElem _ _ hjY]
         exact List.getElem_mem _
       have hmX : X.getD j [] ∈ X := by
         rw [List.getD_eq_getElem _ _ hj]
         exact List.getElem_mem _
       rw [hs.2 _ hmY,hX.2 _ hmX]
     obtain ⟨V,hV,hv⟩ := (teacher_terminal_iff_positive_coverage W X
       (normalize W f X t (P.map fun z => List.replicate q z))).mp
         hterm (X.idxOf x) hidx (hxj.symm ▸ hpos)
     have hnonempty : ∃ Y, Y ∈ f X t (P.map fun z => List.replicate q z) := by
       cases he : f X t (P.map fun z => List.replicate q z) with
       | nil => simp [StudentTeacher976.Adaptivity.normalize,he] at hV
       | cons Y Ys => exact ⟨Y,List.mem_cons_self⟩
     obtain ⟨Y,hY,hrel⟩ := normalized_terminal_batch_has_solution W f X t
       (P.map fun z => List.replicate q z) hnonempty hrawshape hterm
     have hw : HasWitness W X x
         (normalize W f X t (P.map fun z => List.replicate q z)) := by
       refine ⟨Y,hY,?_⟩
       simpa only [hxj] using hrel.2.2 (X.idxOf x) hidx (hxj.symm ▸ hpos)
     simpa only [Nat.zero_add,List.nil_append,hPlen] using hw
end
