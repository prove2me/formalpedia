-- Prove2me | solution 1 for NashStackelberg.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:37:42.889658+00:00
-- url     : https://prove2.me/submissions/cd9d1d72-aaec-4549-bc00-310ef3873efd

import Mathlib
import Definitions.hex_42.hex_94.Def_NashStackelberg_Supplement_HasStackelbergExtForm

open NashStackelberg
open NashStackelberg.Supplement

/-- **Lemma 1: a union of two polyhedra in ℝ³₊ as a Stackelberg feasible region** (Carvalho,
Dragotto, Feijoo, Lodi & Sankaranarayanan, *When Nash Meets Stackelberg*, arXiv:1910.06452v6,
EC §9.1, Lemma 1, p.30).

The set
`𝒮 = {(h, y, w) ∈ ℝ³₊ : h = w, y = 1} ∪ {(h, y, w) ∈ ℝ³₊ : h = 0, y = 0}`
has an extended formulation as the feasible set of a simple Stackelberg game: it is the
projection onto `(h, y, w)` of the feasible region of a simple Stackelberg game whose leader
controls `(h, y, w)` (and possibly extra variables) and whose single follower solves a linear
program with a simple parameterization in the leader's variables.

**Formalization Note.** A point of `ℝ³` is `x : Fin 3 → ℝ` with `h = x 0`, `y = x 1`,
`w = x 2`; `ℝ³₊` requires all three coordinates nonnegative. -/
theorem solution :
    HasStackelbergExtForm
      {x : Fin 3 → ℝ | (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) ∧
        ((x 0 = x 2 ∧ x 1 = 1) ∨ (x 0 = 0 ∧ x 1 = 0))} := by
          let G : FollowerGame (3 + 0) :=
            { K := 1
              d := fun _ => 2
              Q := fun _ => 0
              Q_psd := by intro k v; simp
              c := fun _ => ![1, 1]
              C := fun _ _ => 0
              H := fun _ => !![0, 0, 0; 0, -2, 0]
              r := fun _ => 4
              A := fun _ => !![0, 1, 0; 0, -1, 0; 0, 0, 0; 0, 0, -1]
              B := fun _ => !![-1, 0; -1, 0; 0, -1; 0, 1]
              b := fun _ => ![0, -1, 0, 0] }
          refine ⟨0, G, rfl, fun _ => rfl, 7,
            !![-1, 0, 0; 0, -1, 0; 0, 1, 0; 0, 0, -1; 0, 0, 0; 1, 0, 0; -1, 0, 0],
            fun _ => !![0, 0; 0, 0; 0, 0; 0, 0; -1, 0; 0, -1; 0, 1],
            ![0, 0, 1, 0, -1, 0, 0], ?_⟩
          have hap : ∀ (s : Fin 3 → ℝ) (u : Fin 0 → ℝ), (Fin.append s u : Fin (3 + 0) → ℝ) = s := by
            intro s u
            funext i
            fin_cases i <;> rfl
          ext s
          simp only [Set.mem_setOf_eq, hap, FollowerGame.SOL, IsPNE]
          constructor
          · rintro ⟨⟨hs0, hs1, hs2⟩, hs⟩
            refine ⟨Fin.elim0, fun _ => ![1, s 0], ?_, ?_⟩
            · intro i
              fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
                rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
            · intro i
              fin_cases i
              refine ⟨?_, ?_⟩
              · intro j
                fin_cases j <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
                  rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
              · intro x' hx'
                have f0 := hx' 0
                have f1 := hx' 1
                have f2 := hx' 2
                have f3 := hx' 3
                simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at f0 f1 f2 f3 ⊢
                rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h1] at f0 f1 ⊢ <;> nlinarith
          · rintro ⟨u, y, h1, h2⟩
            have hf := (h2 0).1
            have ho := (h2 0).2
            have l := fun i => h1 i
            have f := fun i => hf i
            simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at l f ho
            have l0 := l 0
            have l1 := l 1
            have l2 := l 2
            have l3 := l 3
            have l4 := l 4
            have l5 := l 5
            have l6 := l 6
            have f0 := f 0
            have f1 := f 1
            have f2 := f 2
            have f3 := f 3
            simp at l0 l1 l2 l3 l4 l5 l6 f0 f1 f2 f3
            have hfeas : ∀ a b : ℝ, s 1 ≤ a → 1 - s 1 ≤ a → 0 ≤ b → b ≤ s 2 →
                y 0 0 + y 0 1 + -(2 * s 1 * y 0 1) + 2 * s 1 * b ≤ a + b := by
              intro a b ha1 ha2 hb1 hb2
              apply ho ![a, b]
              intro i
              fin_cases i <;> simp <;> linarith
            have hm := hfeas (max (s 1) (1 - s 1)) (y 0 1) (le_max_left _ _) (le_max_right _ _) (by linarith) (by linarith)
            have hs1 : s 1 = 1 ∨ s 1 = 0 := by
              rcases le_total (s 1) (1 - s 1) with h | h
              · rw [max_eq_right h] at hm
                right; linarith
              · rw [max_eq_left h] at hm
                left; linarith
            refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
            rcases hs1 with h | h
            · left
              have := hfeas (y 0 0) (s 2) (by linarith) (by linarith) (by linarith) le_rfl
              rw [h] at this
              exact ⟨by linarith, h⟩
            · right
              have := hfeas (y 0 0) 0 (by linarith) (by linarith) le_rfl (by linarith)
              rw [h] at this
              exact ⟨by linarith, h⟩
