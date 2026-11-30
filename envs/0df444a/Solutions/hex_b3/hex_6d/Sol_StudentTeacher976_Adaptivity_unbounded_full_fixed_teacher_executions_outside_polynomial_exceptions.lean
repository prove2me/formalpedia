-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions_outside_polynomial_exceptions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:37:31.747142+00:00
-- url     : https://prove2.me/submissions/34263087-1cd8-4ca1-8e02-53d715bf1e6a

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_40.hex_07.Thm_StudentTeacher976_Adaptivity_eventual_short_traces_outside_polynomial_exceptions_give_advice
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points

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
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
namespace StudentTeacher976.Adaptivity.RobustFullTeacherRuns

/-- Full fixed-teacher runs survive every polynomial-count exceptional vertex set. -/
theorem exists_hard_language (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := by
  classical
  obtain ⟨L,hL,hhard⟩ : ∃L : Language,L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧ L∉DeltaPoly i := by
    simpa only [Set.not_subset] using hardness
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  refine ⟨L,W,hL,?_⟩
  intro q hq f hf hs B p hB N
  by_contra hbad
  have hshort : ∀n k : ℕ,0<n → N≤n → 0<k → k=resource r (n*k) →
      ∀V : Finset Word,(∀a∈V,a∈positiveInputs W n ∧ a∉B n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k := by
    intro n k hn hN hk he V hV hVk
    have he' : k=r (n*k) := by
      simpa only [resource,Nat.max_eq_right (show 1≤n*k by nlinarith)] using he
    have hne : (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length≠k := by
      intro hh
      exact hbad ⟨n,k,V,hn,hN,hk,he',hV,hVk,hh⟩
    have hle := AdviceSemantic.trace_le W f (resource q (n*k)) (V.sort (·≤·)) k
    omega
  apply hhard
  apply eventual_short_traces_outside_polynomial_exceptions_give_advice i L W r q hr hq N B p hB f hf ?_ ?_
  · intro n k hn hN hk he
    exact ⟨hs n k hn hk he,hshort n k hn hN hk he⟩
  · obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
    obtain ⟨d,hd⟩ := polynomial_conversion_fixed_points r hr.2.1 ε hε hbound
    exact ⟨d,fun n hn _=>hd n hn⟩
end StudentTeacher976.Adaptivity.RobustFullTeacherRuns
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := RobustFullTeacherRuns.exists_hard_language i hardness r hr
end
