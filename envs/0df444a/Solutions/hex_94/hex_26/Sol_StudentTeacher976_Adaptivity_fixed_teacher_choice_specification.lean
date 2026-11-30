-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.fixed_teacher_choice_specification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:17:54.526349+00:00
-- url     : https://prove2.me/submissions/5daef539-aa19-4d80-8f7a-94bd84ac2eca

import Theorems.hex_6a.hex_65.Thm_StudentTeacher976_Adaptivity_least_witness_lexicographic_specification

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FixedTeacherChoiceSpec
private theorem sorted_find_min (l : List ℕ) (p : ℕ → Bool)
    (hs : l.Pairwise (· ≤ ·)) (a w : ℕ)
    (hf : l.find? p=some a) (hw : w∈l) (hp : p w=true) : a ≤ w := by
  induction l with
  | nil => simp at hf
  | cons b l ih =>
    obtain ⟨hsb,hsl⟩ := List.pairwise_cons.mp hs
    cases hb : p b
    · have htail : l.find? p=some a := by simpa [List.find?_cons,hb] using hf
      rcases List.mem_cons.mp hw with hw | hw
      · subst w; simp [hb] at hp
      · exact ih hsl htail hw
    · have he : b=a := by simpa [List.find?_cons,hb] using hf
      subst a
      rcases List.mem_cons.mp hw with hw | hw
      · subst w; exact le_rfl
      · exact hsb w hw
private theorem range_sorted (n : ℕ) : (List.range n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb
    have he : b=n := by simpa using hb
    subst b
    exact (List.mem_range.mp ha).le
private theorem range_find (n : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (List.range n).find? p=some j ↔ j<n ∧ p j=true ∧ ∀ h<j,p h=false := by
  constructor
  · intro hf
    refine ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),List.find?_some hf,?_⟩
    intro h hh
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    cases hp : p h
    · rfl
    · have hm := sorted_find_min _ p (range_sorted n) j h hf
        (List.mem_range.mpr (by omega)) hp
      omega
  · rintro ⟨hj,hp,hprev⟩
    cases hf : (List.range n).find? p with
    | none =>
      have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      exact False.elim (hn hp)
    | some k =>
      have hkj := sorted_find_min _ p (range_sorted n) k j hf (List.mem_range.mpr hj) hp
      have hk := List.find?_some hf
      have hke : k=j := by
        by_contra he
        have hlt : k<j := by omega
        rw [hprev k hlt] at hk
        cases hk
      simpa only [hke] using hf

theorem specification {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B : List (List Word)) :
    (teacher W X B=none ↔ ∀ j<X.length,
      (∃ w,ValidWitness W (X.getD j []) w) →
        ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
    ∀ z : TupleReply, teacher W X B=some z ↔
      ∃ (j : ℕ) (w : Word), j<X.length ∧
        (∃ v,ValidWitness W (X.getD j []) v) ∧
        (¬ ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
        (∀ h<j,(∃ v,ValidWitness W (X.getD h []) v) →
          ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h [])) ∧
        leastWitness W (X.getD j [])=some w ∧
        z=(j,(List.range X.length).map fun h =>
          if h=j then w else List.replicate (W.length.eval (X.getD h []).length) false) := by
  classical
  let p := fun j => decide ((∃ w,ValidWitness W (X.getD j []) w) ∧
    ¬∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j []))
  have hp (j : ℕ) : p j=true ↔ (∃ w,ValidWitness W (X.getD j []) w) ∧
      ¬∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j []) := by simp [p]
  have hprev (j : ℕ) : (∀ h<j,p h=false) ↔
      ∀ h<j,(∃ v,ValidWitness W (X.getD h []) v) →
        ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h []) := by
    simp only [p,decide_eq_false_iff_not,not_and,not_not]
  have hsome (z : TupleReply) : teacher W X B=some z ↔
      ∃ (j : ℕ) (w : Word), j<X.length ∧
        (∃ v,ValidWitness W (X.getD j []) v) ∧
        (¬ ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
        (∀ h<j,(∃ v,ValidWitness W (X.getD h []) v) →
          ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h [])) ∧
        leastWitness W (X.getD j [])=some w ∧
        z=(j,(List.range X.length).map fun h =>
          if h=j then w else List.replicate (W.length.eval (X.getD h []).length) false) := by
    constructor
    · intro hz
      unfold teacher at hz
      obtain ⟨j,hj,hrest⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp hrest
      have hh := (range_find X.length p j).mp hj
      exact ⟨j,w,hh.1,(hp j).mp hh.2.1 |>.1,(hp j).mp hh.2.1 |>.2,
        (hprev j).mp hh.2.2,hw,he.symm⟩
    · rintro ⟨j,w,hj,hpos,hunc,hmin,hw,rfl⟩
      have hf := (range_find X.length p j).mpr ⟨hj,(hp j).mpr ⟨hpos,hunc⟩,(hprev j).mpr hmin⟩
      change ((List.range X.length).find? p).bind _ = _
      rw [hf]
      simp only [Option.bind_some,hw,Option.map_some]
  refine ⟨?_,hsome⟩
  constructor
  · intro hn j hj hpos
    by_contra hunc
    have hps := (hp j).mpr ⟨hpos,hunc⟩
    have hex : ((List.range X.length).find? p).isSome := List.find?_isSome.mpr
      ⟨j,List.mem_range.mpr hj,hps⟩
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp hex
    have hkp := (hp k).mp (List.find?_some hk)
    have hne : leastWitness W (X.getD k [])≠none := by
      intro he
      exact (least_witness_lexicographic_specification W _).1.mp he hkp.1
    cases hw : leastWitness W (X.getD k []) with
    | none => exact hne hw
    | some w =>
      have ht : teacher W X B=some (k,(List.range X.length).map fun h =>
          if h=k then w else List.replicate (W.length.eval (X.getD h []).length) false) := by
        change ((List.range X.length).find? p).bind _ = _
        rw [hk]
        simp only [Option.bind_some,hw,Option.map_some]
      rw [hn] at ht
      cases ht
  · intro hcover
    have hf : (List.range X.length).find? p=none := by
      apply List.find?_eq_none.mpr
      intro j hj hpass
      obtain ⟨hpos,hunc⟩ := (hp j).mp hpass
      exact hunc (hcover j (List.mem_range.mp hj) hpos)
    change ((List.range X.length).find? p).bind _ = none
    rw [hf]
    rfl
end StudentTeacher976.Adaptivity.FixedTeacherChoiceSpec
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B : List (List Word)) :
    (teacher W X B=none ↔ ∀ j<X.length,
      (∃ w,ValidWitness W (X.getD j []) w) →
        ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
    ∀ z : TupleReply, teacher W X B=some z ↔
      ∃ (j : ℕ) (w : Word), j<X.length ∧
        (∃ v,ValidWitness W (X.getD j []) v) ∧
        (¬ ∃ Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ∧
        (∀ h<j,(∃ v,ValidWitness W (X.getD h []) v) →
          ∃ Y∈B,ValidWitness W (X.getD h []) (Y.getD h [])) ∧
        leastWitness W (X.getD j [])=some w ∧
        z=(j,(List.range X.length).map fun h =>
          if h=j then w else List.replicate (W.length.eval (X.getD h []).length) false) := FixedTeacherChoiceSpec.specification W X B
end
