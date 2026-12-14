-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P10.smLemmaV1_orderedPauliDifferences
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:08.987344+00:00
-- url     : https://prove2.me/submissions/b2c69f26-de1a-4179-88a6-4e3cb5dd1c15

import Definitions.hex_0b.hex_33.Def_QAlgorithms_Papers_Independent_Extend50_P10

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P10

private lemma bit_of_label_eq {n : ℕ} {x y : Qubits n} {i : Fin n}
    (h : augmentedZLabel x (some i) = augmentedZLabel y (some i)) : x i = y i := by
  cases hx : x i <;> cases hy : y i <;>
    first | rfl | norm_num [augmentedZLabel, hx, hy] at h

private lemma recover_entries {a b c d x y z w : ℝ}
    (hab : a ≠ b) (hi : a - b = c - d) (hii : a * a - b * b = c * c - d * d)
    (hj : x - y = z - w) (hij : a * x - b * y = c * z - d * w) :
    x = z ∧ y = w := by
  have hs : a + b = c + d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination hii - (c + d) * hi
  have hac : a = c := by linarith only [hi, hs]
  have hbd : b = d := by linarith only [hi, hs]
  rw [← hac, ← hbd] at hij
  have hx : x = z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination hij - b * hj
  exact ⟨hx, by linarith only [hx, hj]⟩

theorem solution (n : ℕ) (_hn : 1 ≤ n)
    (u1 v1 u2 v2 : Qubits n) (h1 : u1 ≠ v1) (h2 : u2 ≠ v2)
    (hpairs : (u1, v1) ≠ (u2, v2)) :
    quadraticPauliLabel u1 - quadraticPauliLabel v1 ≠
      quadraticPauliLabel u2 - quadraticPauliLabel v2 := by
  intro h
  clear h2 -- A single differing bit in the first pair suffices.
  obtain ⟨i, hi⟩ : ∃ i, u1 i ≠ v1 i := by
    by_contra! hall
    exact h1 (funext hall)
  have hab : augmentedZLabel u1 (some i) ≠ augmentedZLabel v1 (some i) :=
    fun he => hi (bit_of_label_eq he)
  have first (j : Fin n) :
      augmentedZLabel u1 (some j) - augmentedZLabel v1 (some j) =
      augmentedZLabel u2 (some j) - augmentedZLabel v2 (some j) := by
    simpa [quadraticPauliLabel, augmentedZLabel] using congrFun h (none, some j)
  have row (j : Fin n) :
      augmentedZLabel u1 (some i) * augmentedZLabel u1 (some j) -
        augmentedZLabel v1 (some i) * augmentedZLabel v1 (some j) =
      augmentedZLabel u2 (some i) * augmentedZLabel u2 (some j) -
        augmentedZLabel v2 (some i) * augmentedZLabel v2 (some j) := by
    exact congrFun h (some i, some j)
  have bits (j : Fin n) : u1 j = u2 j ∧ v1 j = v2 j := by
    obtain ⟨hu, hv⟩ := recover_entries hab (first i) (row i) (first j) (row j)
    exact ⟨bit_of_label_eq hu, bit_of_label_eq hv⟩
  exact hpairs (Prod.ext (funext fun j => (bits j).1) (funext fun j => (bits j).2))
