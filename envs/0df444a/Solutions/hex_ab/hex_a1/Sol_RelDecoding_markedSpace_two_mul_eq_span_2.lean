-- Prove2me | solution 2 for RelDecoding.markedSpace_two_mul_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:25.234293+00:00
-- url     : https://prove2.me/submissions/7f103844-7737-4302-b51f-236f4dd3f413

import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace

set_option autoImplicit false
open RelDecoding

private def alg_adjWord {s : ℕ} (w : List (Fin s × Bool)) : List (Fin s × Bool) :=
  w.reverse.map (fun l => (l.1, !l.2))

private theorem alg_adjWord_length {s : ℕ} (w : List (Fin s × Bool)) :
    (alg_adjWord w).length = w.length := by
  simp [alg_adjWord]

private theorem alg_wordEval_append {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (u v : List (Fin s × Bool)) :
    wordEval a (u ++ v) = wordEval a u * wordEval a v := by
  simp [wordEval, List.map_append, List.prod_append]

private theorem alg_letterEval_flip {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (l : Fin s × Bool) :
    letterEval a (l.1, !l.2) = star (letterEval a l) := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [letterEval]

private theorem alg_wordEval_adjWord {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (w : List (Fin s × Bool)) :
    wordEval a (alg_adjWord w) = star (wordEval a w) := by
  induction w with
  | nil => simp [alg_adjWord, wordEval]
  | cons l w ih =>
      calc
        wordEval a (alg_adjWord (l :: w)) =
            wordEval a (alg_adjWord w) * letterEval a (l.1, !l.2) := by
          simp [alg_adjWord, wordEval, List.reverse_cons, List.prod_append]
        _ = star (wordEval a w) * star (letterEval a l) := by
          rw [ih, alg_letterEval_flip a l]
        _ = star (wordEval a (l :: w)) := by
          simp [wordEval, star_mul]

private theorem alg_word_mem {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {D : ℕ} (w : List (Fin s × Bool))
    (hw : w.length ≤ D) : wordEval a w ∈ markedSpace a D :=
  Submodule.subset_span ⟨w, hw, rfl⟩

private theorem alg_star_mem_marked {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {D : ℕ} {X : genAlg a}
    (hX : X ∈ markedSpace a D) : star X ∈ markedSpace a D := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
      rcases hX with ⟨w, hw, rfl⟩
      rw [← alg_wordEval_adjWord a w]
      exact alg_word_mem a (alg_adjWord w) (by simpa only [alg_adjWord_length] using hw)
  | zero => simpa using (markedSpace a D).zero_mem
  | add X Y hX hY ihX ihY =>
      simpa only [star_add] using (markedSpace a D).add_mem ihX ihY
  | smul c X hX ih =>
      simpa only [star_smul] using (markedSpace a D).smul_mem (star c) ih

private theorem alg_mul_mem_marked {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {D E : ℕ} {X Y : genAlg a}
    (hX : X ∈ markedSpace a D) (hY : Y ∈ markedSpace a E) :
    X * Y ∈ markedSpace a (D + E) := by
  induction hX, hY using Submodule.span_induction₂ with
  | mem_mem X Y hX hY =>
      rcases hX with ⟨u, hu, rfl⟩
      rcases hY with ⟨v, hv, rfl⟩
      rw [← alg_wordEval_append]
      exact alg_word_mem a (u ++ v) (by simpa using Nat.add_le_add hu hv)
  | zero_left => simp
  | zero_right => simp
  | add_left X Y Z hX hY hZ ihX ihY =>
      simpa only [add_mul] using (markedSpace a (D + E)).add_mem ihX ihY
  | add_right X Y Z hX hY hZ ihY ihZ =>
      simpa only [mul_add] using (markedSpace a (D + E)).add_mem ihY ihZ
  | smul_left c X Y hX hY ih =>
      simpa only [smul_mul_assoc] using (markedSpace a (D + E)).smul_mem c ih
  | smul_right c X Y hX hY ih =>
      simpa only [mul_smul_comm] using (markedSpace a (D + E)).smul_mem c ih

theorem solution {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (D : ℕ) :
    markedSpace a (2 * D) = Submodule.span ℂ
      {Z | ∃ X ∈ markedSpace a D, ∃ Y ∈ markedSpace a D, Z = star X * Y} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro Z ⟨w, hw, rfl⟩
    apply Submodule.subset_span
    refine ⟨star (wordEval a (w.take D)), ?_, wordEval a (w.drop D), ?_, ?_⟩
    · exact alg_star_mem_marked a (alg_word_mem a (w.take D) (by simp))
    · exact alg_word_mem a (w.drop D) (by simpa only [List.length_drop] using (by omega : w.length - D ≤ D))
    · rw [star_star, ← alg_wordEval_append, List.take_append_drop]
  · apply Submodule.span_le.mpr
    rintro Z ⟨X, hX, Y, hY, rfl⟩
    change star X * Y ∈ markedSpace a (2 * D)
    simpa only [two_mul] using alg_mul_mem_marked a (alg_star_mem_marked a hX) hY

#print axioms solution
