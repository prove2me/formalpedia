-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.teacher_terminal_iff_positive_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:36:44.884399+00:00
-- url     : https://prove2.me/submissions/7d1743ae-6b05-475a-9b3e-7310d35c4339

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

private theorem words_spec (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength, ih]

private theorem least_witness_exists {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {x : Word} (hx : ∃ y, ValidWitness W x y) :
    ∃ y, leastWitness W x = some y := by
  classical
  obtain ⟨y,hylen,hy⟩ := hx
  have hex : ∃ y ∈ wordsOfLength (W.length.eval x.length), W.test x y :=
    ⟨y,(words_spec _ _).mpr hylen,hy⟩
  have hn : (leastWitness W x).isSome := by
    simpa [leastWitness,List.find?_isSome] using hex
  exact Option.isSome_iff_exists.mp hn

/-- The fixed teacher is terminal exactly when all positive coordinates are covered. -/
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (batch : List (List Word)) :
    teacher W X batch = none ↔
      ∀ j : ℕ, j < X.length → (∃ w, ValidWitness W (X.getD j []) w) →
        ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
  classical
  constructor
  · intro h j hj hpos
    by_contra hn
    have hex : ∃ a ∈ List.range X.length, (∃ z, ValidWitness W (X.getD a []) z) ∧
        ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a []) :=
      ⟨j,List.mem_range.mpr hj,hpos,hn⟩
    have hs : ((List.range X.length).find? (fun a => decide
      ((∃ z, ValidWitness W (X.getD a []) z) ∧
        ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a [])))).isSome := by
      simpa [List.find?_isSome] using hex
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hs
    have hp : (∃ z, ValidWitness W (X.getD a []) z) ∧
        ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a []) := by
      simpa using List.find?_some ha
    obtain ⟨w,hw⟩ := least_witness_exists W hp.1
    unfold teacher at h
    rw [ha] at h
    simp only [Option.bind_some,hw,Option.map_some] at h
    cases h
  · intro hcover
    have hf : (List.range X.length).find? (fun a => decide
        ((∃ z, ValidWitness W (X.getD a []) z) ∧
          ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a []))) = none := by
      apply List.find?_eq_none.mpr
      intro a ha
      have hn : ¬ ((∃ z, ValidWitness W (X.getD a []) z) ∧
          ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a [])) := by
        intro hh
        exact hh.2 (hcover a (List.mem_range.mp ha) hh.1)
      simpa using hn
    simp only [teacher,hf,Option.bind_none]
