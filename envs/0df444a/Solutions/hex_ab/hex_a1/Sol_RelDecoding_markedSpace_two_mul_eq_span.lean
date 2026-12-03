-- Prove2me | solution 1 for RelDecoding.markedSpace_two_mul_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:21.244482+00:00
-- url     : https://prove2.me/submissions/f973e3f7-f63a-4807-b024-35d9fe9a32ab

import Mathlib
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace

set_option autoImplicit false

open RelDecoding

private def alg_flipLetter {s : ℕ} (l : Fin s × Bool) : Fin s × Bool :=
  (l.1, !l.2)

private theorem alg_letterEval_flip {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (l : Fin s × Bool) :
    letterEval a (alg_flipLetter l) = star (letterEval a l) := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [alg_flipLetter, letterEval]

private theorem alg_wordEval_nil {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) : wordEval a [] = 1 := rfl

private theorem alg_wordEval_cons {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (l : Fin s × Bool)
    (w : List (Fin s × Bool)) :
    wordEval a (l :: w) = letterEval a l * wordEval a w := rfl

private theorem alg_wordEval_append {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (w v : List (Fin s × Bool)) :
    wordEval a (w ++ v) = wordEval a w * wordEval a v := by
  simp [wordEval, List.map_append, List.prod_append]

private theorem alg_wordEval_revStar {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (w : List (Fin s × Bool)) :
    wordEval a (w.reverse.map alg_flipLetter) = star (wordEval a w) := by
  induction w with
  | nil => simp [wordEval]
  | cons l w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      alg_wordEval_append, alg_wordEval_cons, alg_wordEval_nil, mul_one]
    rw [ih, alg_letterEval_flip, star_mul]

private theorem alg_star_mul_mem {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (D : ℕ) {X Y : genAlg a}
    (hX : X ∈ markedSpace a D) (hY : Y ∈ markedSpace a D) :
    star X * Y ∈ markedSpace a (2 * D) := by
  refine Submodule.span_induction₂
    (p := fun X Y _ _ => star X * Y ∈ markedSpace a (2 * D))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hX hY
  · rintro x y ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
    apply Submodule.subset_span
    refine ⟨w.reverse.map alg_flipLetter ++ v, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_reverse]
      omega
    · rw [alg_wordEval_append, alg_wordEval_revStar]
  · intro y hy
    simp
  · intro x hx
    simp
  · intro x y z hx hy hz h1 h2
    simpa only [star_add, add_mul] using
      (markedSpace a (2 * D)).add_mem h1 h2
  · intro x y z hx hy hz h1 h2
    simpa only [mul_add] using
      (markedSpace a (2 * D)).add_mem h1 h2
  · intro r x y hx hy hxy
    simpa only [star_smul, smul_mul_assoc] using
      (markedSpace a (2 * D)).smul_mem (star r) hxy
  · intro r x y hx hy hxy
    simpa only [mul_smul_comm] using
      (markedSpace a (2 * D)).smul_mem r hxy


theorem solution {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (D : ℕ) :
    markedSpace a (2 * D) = Submodule.span ℂ
      {Z | ∃ X ∈ markedSpace a D, ∃ Y ∈ markedSpace a D, Z = star X * Y} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨w, hw, rfl⟩
    have hleft : star (wordEval a (w.take D)) ∈ markedSpace a D := by
      apply Submodule.subset_span
      refine ⟨(w.take D).reverse.map alg_flipLetter, ?_, ?_⟩
      · simp only [List.length_map, List.length_reverse, List.length_take]
        omega
      · exact alg_wordEval_revStar a (w.take D)
    have hright : wordEval a (w.drop D) ∈ markedSpace a D := by
      apply Submodule.subset_span
      refine ⟨w.drop D, ?_, rfl⟩
      simp only [List.length_drop]
      omega
    apply Submodule.subset_span
    refine ⟨star (wordEval a (w.take D)), hleft, wordEval a (w.drop D), hright, ?_⟩
    rw [star_star, ← alg_wordEval_append, List.take_append_drop]
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨X, hX, Y, hY, rfl⟩
    exact alg_star_mul_mem a D hX hY
