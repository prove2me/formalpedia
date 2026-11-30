-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.known_witness_simulation_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:45:48.540314+00:00
-- url     : https://prove2.me/submissions/6e3255ff-3a33-4145-a7c3-143c90db1074

import Theorems.hex_ef.hex_52.Thm_StudentTeacher976_Adaptivity_normalized_terminal_batch_has_solution
import Theorems.hex_c2.hex_9c.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_stabilizes
import Theorems.hex_7e.hex_fe.Thm_StudentTeacher976_Adaptivity_teacher_terminal_iff_positive_coverage
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short
import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation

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
namespace StudentTeacher976.Adaptivity.AdviceSemantic
theorem trace_short {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k  := by
  exact fixed_teacher_trace_short W f n k q X hX hfshape hwin

 theorem terminal_before {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (k : ℕ)
     (hshort : (fixedTrace W f q X k).length < k) :
     ∃ t < k, (fixedTrace W f q X t).length = t ∧
       teacher W X (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none := by
   induction k with
   | zero => simp at hshort
   | succ k ih =>
     by_cases hs : (fixedTrace W f q X k).length < k
     · obtain ⟨t,ht,hlen,hterm⟩ := ih hs
       exact ⟨t,by omega,hlen,hterm⟩
     · have hlen : (fixedTrace W f q X k).length = k := by have := trace_le W f q X k; omega
       refine ⟨k,by omega,hlen,?_⟩
       rw [fixedTrace, if_neg hs] at hshort
       cases ht : teacher W X (normalize W f X k ((fixedTrace W f q X k).map fun z => List.replicate q z)) with
       | none => rfl
       | some z => simp [ht,hlen] at hshort

 theorem trace_mem_succ {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
     ∀ z ∈ fixedTrace W f q X t, z ∈ fixedTrace W f q X (t+1) := by
   intro z hz
   rw [fixedTrace]
   split
   · exact hz
   · split
     · exact hz
     · exact List.mem_append_left _ hz

 theorem trace_mem_mono {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) {t k : ℕ} (htk : t ≤ k) :
     ∀ z ∈ fixedTrace W f q X t, z ∈ fixedTrace W f q X k := by
   induction k with
   | zero =>
     have he : t=0 := by omega
     subst t
     exact fun _ h => h
   | succ k ih =>
     by_cases he : t=k+1
     · subst t; exact fun _ h => h
     · intro z hz
       exact trace_mem_succ W f q X k z (ih (by omega) z hz)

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

 theorem find_narrow_none {α : Type} (l : List α) (p q : α → Bool)
     (h : l.find? p = none) : l.find? (fun b => p b && q b) = none := by
   induction l with
   | nil => rfl
   | cons b l ih =>
     have hb : p b ≠ true := by intro hb; simp [List.find?_cons,hb] at h
     have hh : l.find? p = none := by simpa [List.find?_cons,hb] using h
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

 theorem cutTeacher_none {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) (h : teacher W X batch = none) :
     cutTeacher W X x batch = none := by
   classical
   unfold teacher at h
   unfold cutTeacher
   generalize hp : (List.range X.length).find? (fun j => decide
     ((∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) = found at h ⊢
   cases found with
   | none =>
     rw [find_narrow_none _ _ _ hp]
     rfl
   | some j =>
     have hjp : (∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
       simpa using List.find?_some hp
     obtain ⟨w,hw,hvalid⟩ := leastWitness_spec W hjp.1
     simp only [Option.bind_some,hw,Option.map_some] at h
     cases h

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

 noncomputable def cutTrace {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) : ℕ → List TupleReply
   | 0 => []
   | t+1 =>
     let replies := cutTrace W f q X x t
     if replies.length < t then replies
     else match cutTeacher W X x (normalize W f X t (replies.map fun z => List.replicate q z)) with
       | none => replies
       | some z => replies++[z]

 theorem cutTrace_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (k : ℕ)
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x) :
     ∀ t ≤ k, cutTrace W f q X x t = fixedTrace W f q X t := by
   intro t
   induction t with
   | zero => intro ht; rfl
   | succ t ih =>
     intro ht
     rw [cutTrace, fixedTrace, ih (by omega)]
     split
     · rfl
     · cases hh : teacher W X (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) with
       | none => rw [cutTeacher_none W X x _ hh]
       | some z =>
         have hz : z ∈ fixedTrace W f q X (t+1) := by
           simp [fixedTrace,hh,show ¬ (fixedTrace W f q X t).length < t by assumption]
         have hx := havoid z (trace_mem_mono W f q X ht z hz)
         rw [cutTeacher_some W X x _ z hh hx]

 theorem teacher_none_covers {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (batch : List (List Word)) (j : ℕ) (hj : j < X.length)
     (hpos : ∃ w, ValidWitness W (X.getD j []) w) (h : teacher W X batch = none) :
     ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])  := by
   exact (teacher_terminal_iff_positive_coverage W X batch).mp h j hj hpos

 def CutAccepts {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q k : ℕ) (X : List Word) (x : Word) (j : ℕ) : Prop :=
   ∃ t < k, ∃ Y ∈ normalize W f X t ((cutTrace W f q X x t).map fun z => List.replicate q z),
     ValidWitness W x (Y.getD j [])

 theorem cut_accept_sound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q k : ℕ) (X : List Word) (x : Word) (j : ℕ)
     (h : CutAccepts W f q k X x j) : x ∈ L := by
   obtain ⟨t,ht,Y,hY,hlen,hvalid⟩ := h
   exact (W.represents x).mpr ⟨Y.getD j [],hlen,hvalid⟩

 theorem cut_accept_complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (X : List Word) (x : Word) (j : ℕ)
     (hX : TupleShape n k X) (hj : j < X.length) (hxj : X.getD j [] = x)
     (hpos : ∃ w, ValidWitness W x w)
     (hfshape : TupleStudentShape W n k q f)
     (hwin : TupleStudentWins W n k q (normalize W f))
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x) :
     CutAccepts W f q k X x j := by
   obtain ⟨t,ht,hlen,hterm⟩ := terminal_before W f q X k (trace_short W f n k q X hX hfshape hwin)
   have hcover := teacher_none_covers W X
     (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) j hj (hxj.symm ▸ hpos) hterm
   obtain ⟨Y,hY,hvalid⟩ := hcover
   refine ⟨t,ht,Y,?_,?_⟩
   · simpa only [cutTrace_eq W f q X x k havoid t (Nat.le_of_lt ht)] using hY
   · simpa only [hxj] using hvalid

 theorem good_pair_recognized {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (hk : 0 < k) (S : Finset Word) (x : Word)
     (hg : GoodPair W n k q f S x)
     (hfshape : TupleStudentShape W n k q f)
     (hwin : TupleStudentWins W n k q (normalize W f)) :
     ∃ j < (orderedInput S x).length, CutAccepts W f q k (orderedInput S x) x j := by
   classical
   obtain ⟨hcard,hS,hx,hnot,havoid⟩ := hg
   have hmem : x ∈ orderedInput S x := by simp [orderedInput]
   obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp hmem
   have hxj : (orderedInput S x).getD j [] = x := by rw [List.getD_eq_getElem _ _ hj,hget]
   have hX : TupleShape n k (orderedInput S x) := by
     constructor
     · simp only [orderedInput,Finset.length_sort,Finset.card_insert_of_notMem hnot,hcard]
       omega
     · intro a ha
       have hsa : a=x ∨ a ∈ S := by simpa [orderedInput] using ha
       rcases hsa with rfl | hsa
       · exact hx.1
       · exact (hS a hsa).1
   exact ⟨j,hj,cut_accept_complete W f n k q _ x j hX hj hxj hx.2 hfshape hwin havoid⟩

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

 noncomputable def knownTrace {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word) : ℕ → List TupleReply
   | 0 => []
   | t+1 =>
     let replies := knownTrace W f q X x wit t
     if replies.length < t then replies
     else match knownTeacher W X x wit (normalize W f X t (replies.map fun z => List.replicate q z)) with
       | none => replies
       | some z => replies++[z]

 theorem knownTrace_eq_cut {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) (t : ℕ) :
     knownTrace W f q X x wit t = cutTrace W f q X x t := by
   induction t with
   | zero => rfl
   | succ t ih =>
     simp only [knownTrace,cutTrace,ih,knownTeacher_eq_cut W X x wit _ hknown]

 theorem knownTeacher_wit_congr {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit0 wit1 : Word → Word) (batch : List (List Word))
     (h : ∀ a ∈ X, a ≠ x → wit0 a=wit1 a) :
     knownTeacher W X x wit0 batch=knownTeacher W X x wit1 batch := by
   classical
   unfold knownTeacher
   cases hh : (List.range X.length).find? (fun j => decide
       (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) with
   | none => rfl
   | some j =>
     have hj : j < X.length := List.mem_range.mp (List.mem_of_find?_eq_some hh)
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
     have hx : X.getD j [] ≠ x := by
       have hp : X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
         simpa using List.find?_some hh
       exact hp.1
     simp only [Option.map_some,h _ hm hx]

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
     have hc := AdviceSemantic.cutTeacher_some W X x _ _ hteach hax
     rw [← AdviceSemantic.knownTeacher_eq_cut W X x wit _ hknown] at hc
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
