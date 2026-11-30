-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.least_witness_lexicographic_specification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:14:40.983617+00:00
-- url     : https://prove2.me/submissions/43cef796-feb5-4269-93fd-4689f0a68196

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SourceLeastWitness
open QAdvFew.PoQOracle

theorem words_spec (n : ℕ) (w : Word) : w∈wordsOfLength n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength,ih]

theorem words_sorted (n : ℕ) : (wordsOfLength n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply ih.imp
      intro a b hab
      rcases lt_or_eq_of_le hab with hab | rfl
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hab⟩))
      · exact le_rfl
    · apply List.pairwise_map.mpr
      apply ih.imp
      intro a b hab
      rcases lt_or_eq_of_le hab with hab | rfl
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hab⟩))
      · exact le_rfl
    · intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inl (Bool.lt_iff.mpr ⟨rfl,rfl⟩)))

theorem sorted_find_min (l : List Word) (p : Word → Bool)
    (hs : l.Pairwise (· ≤ ·)) (a w : Word)
    (hf : l.find? p=some a) (hw : w∈l) (hp : p w=true) : a ≤ w := by
  induction l with
  | nil => simp at hf
  | cons b l ih =>
    obtain ⟨hsb,hsl⟩ := List.pairwise_cons.mp hs
    cases hb : p b
    · have htail : l.find? p=some a := by simpa [List.find?_cons,hb] using hf
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        simp [hb] at hp
      · exact ih hsl htail hw
    · have he : b=a := by simpa [List.find?_cons,hb] using hf
      subst a
      rcases List.mem_cons.mp hw with hw | hw
      · subst w
        exact le_rfl
      · exact hsb w hw

theorem some_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (x w : Word) (h : leastWitness W x=some w) :
    w.length=W.length.eval x.length ∧ W.test x w := by
  classical
  have hf : (wordsOfLength (W.length.eval x.length)).find? (fun y => decide (W.test x y))=some w := h
  have htest := List.find?_some hf
  exact ⟨(words_spec _ _).mp (List.mem_of_find?_eq_some hf),by simpa using htest⟩


end StudentTeacher976.Adaptivity.SourceLeastWitness
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.LeastWitnessLexicographicSpec
open SourceLeastWitness

theorem specification {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x : Word) :
    (leastWitness W x=none ↔ ¬ ∃ w,ValidWitness W x w) ∧
    ∀ w : Word, leastWitness W x=some w ↔
      ValidWitness W x w ∧ ∀ v : Word,ValidWitness W x v → w≤v := by
  classical
  have some_iff (w : Word) : leastWitness W x=some w ↔
      ValidWitness W x w ∧ ∀ v : Word,ValidWitness W x v → w≤v := by
    constructor
    · intro hw
      refine ⟨some_valid W x w hw,?_⟩
      intro v hv
      exact sorted_find_min _ _ (words_sorted _) w v hw ((words_spec _ _).mpr hv.1)
        (by simpa using hv.2)
    · rintro ⟨hw,hmin⟩
      have hs : (leastWitness W x).isSome := by
        simpa only [leastWitness,List.find?_isSome,decide_eq_true_eq] using
          (show ∃ v∈wordsOfLength (W.length.eval x.length),W.test x v from
            ⟨w,(words_spec _ _).mpr hw.1,hw.2⟩)
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
      have hvvalid := some_valid W x v hv
      have hvw : v≤w := sorted_find_min _ _ (words_sorted _) v w hv
        ((words_spec _ _).mpr hw.1) (by simpa using hw.2)
      have hwv : w≤v := hmin v hvvalid
      simpa only [le_antisymm hvw hwv] using hv
  refine ⟨?_,some_iff⟩
  constructor
  · intro hn ⟨w,hw⟩
    have hs : (leastWitness W x).isSome := by
      simpa only [leastWitness,List.find?_isSome,decide_eq_true_eq] using
        (show ∃ v∈wordsOfLength (W.length.eval x.length),W.test x v from
          ⟨w,(words_spec _ _).mpr hw.1,hw.2⟩)
    simp only [hn,Option.isSome_none,Bool.false_eq_true] at hs
  · intro hn
    cases he : leastWitness W x with
    | none => rfl
    | some w => exact False.elim (hn ⟨w,(some_iff w).mp he |>.1⟩)
end StudentTeacher976.Adaptivity.LeastWitnessLexicographicSpec
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x : Word) :
    (leastWitness W x=none ↔ ¬ ∃ w,ValidWitness W x w) ∧
    ∀ w : Word, leastWitness W x=some w ↔
      ValidWitness W x w ∧ ∀ v : Word,ValidWitness W x v → w≤v := LeastWitnessLexicographicSpec.specification W x
end
