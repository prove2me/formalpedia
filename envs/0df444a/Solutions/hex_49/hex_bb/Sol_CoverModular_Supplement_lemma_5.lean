-- Prove2me | solution 1 for CoverModular.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T17:04:39.849697+00:00
-- url     : https://prove2.me/submissions/5c6d8c2d-cf6d-4249-8cce-999bd779b5fb

import Mathlib
import Definitions.hex_77.hex_b9.Def_CoverModular_Supplement_intPoints

open CoverModular CoverModular.Supplement

-- riskiest
/- For an integer value `z` and real bound `r`, `z ≤ r` holds exactly when `z ≤ ⌊r⌋`. -/
lemma lem_floor_cast_iff (z : ℤ) (r : ℝ) : (z : ℝ) ≤ r ↔ (z : ℝ) ≤ (⌊r⌋ : ℝ) := by
  have h1 : (z : ℤ) ≤ ⌊r⌋ ↔ (z : ℝ) ≤ r := by
    show (z : ℤ) ≤ ⌊r⌋ ↔ (z : ℝ) ≤ r
    exact Int.le_floor
  have h2 : (z : ℝ) ≤ (⌊r⌋ : ℝ) ↔ (z : ℤ) ≤ ⌊r⌋ := by
    show (z : ℝ) ≤ (⌊r⌋ : ℝ) ↔ (z : ℤ) ≤ ⌊r⌋
    exact Int.cast_le
  exact h1.symm.trans h2.symm

/- If the sets are equal, greatestness of a value in the image is unchanged. -/
lemma lem_isGreatest_image_eq {α β : Type*} [LE β] (f : α → β) {s s' : Set α} (h : s = s') {v : β} :
    IsGreatest (f '' s) v ↔ IsGreatest (f '' s') v := by
  exact ⟨fun hg => by simpa [← h] using hg, fun hg => by simpa [h] using hg⟩

/-- **Lemma 5** (DeValve, Pekeč, Wei, *Approximate submodularity in network design problems*,
SSRN 3844987, Appendix A.3, Lemma 5, p.43). For an integer matrix `a_ij ∈ ℤ` and `b ∈ ℝ^m`,
with `P(b) = {x ∈ ℤⁿ | ∑_j a_ij x_j ≤ b_i, 1 ≤ i ≤ m}` and `⌊b⌋` the element-wise floor,
`P(b) = P(⌊b⌋)`, and for every `c ∈ ℝⁿ`,
`max{∑_j c_j x_j | x ∈ P(b)} = max{∑_j c_j x_j | x ∈ P(⌊b⌋)}`.

**Formalization Note** The equality of maxima is stated for every candidate value `v`: `v` is the
greatest objective value over `P(b)` iff it is the greatest over `P(⌊b⌋)`. So one maximum exists
iff the other does, and then they are equal; no attainment is assumed. -/
theorem solution {m n : ℕ} (a : Fin m → Fin n → ℤ) (b : Fin m → ℝ) :
    intPoints a b = intPoints a (fun i => (⌊b i⌋ : ℝ)) ∧
      ∀ (c : Fin n → ℝ) (v : ℝ),
        IsGreatest ((fun x : Fin n → ℤ => ∑ j, c j * (x j : ℝ)) '' intPoints a b) v ↔
          IsGreatest ((fun x : Fin n → ℤ => ∑ j, c j * (x j : ℝ)) ''
            intPoints a (fun i => (⌊b i⌋ : ℝ))) v := by
  have h_eq : intPoints a b = intPoints a (fun i => (⌊b i⌋ : ℝ)) := by
    ext x
    simp [intPoints]
    constructor
    · intro h i
      simpa using (lem_floor_cast_iff (∑ j : Fin n, a i j * x j) (b i)).mp (by simpa using h i)
    · intro h i
      simpa using (lem_floor_cast_iff (∑ j : Fin n, a i j * x j) (b i)).mpr (by simpa using h i)
  constructor
  · exact h_eq
  · intro c v
    exact lem_isGreatest_image_eq (fun x : Fin n → ℤ => ∑ j, c j * (x j : ℝ)) h_eq
