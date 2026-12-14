-- Prove2me | solution 1 for ColourApproxDecode.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:34:47.136432+00:00
-- url     : https://prove2.me/submissions/c2cbeb87-8592-4895-8a46-266367089526

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

open ColourApproxDecode

/-!
# Lemma 9: the rhombus-tree has fewer than `L ^ 2` rhombuses, `L = 2 ^ ℓ`

The tree is the union, over the depths `n < ℓ`, of the images of the index squares
`[0, 2 ^ n) × [0, 2 ^ n)`. A union bound and the fact that an image is no larger than its domain
bound its size by `∑ n < ℓ, 2 ^ n * 2 ^ n`, and this geometric sum is smaller than `(2 ^ ℓ) ^ 2`.
The hypothesis `1 ≤ ℓ` and the offset play no role.
-/

/-- The integer interval `[0, 2 ^ n)` has exactly `2 ^ n` elements. -/
private theorem card_Ico_two_pow (n : ℕ) : (Finset.Ico (0 : ℤ) (2 ^ n)).card = 2 ^ n := by
  rw [Int.card_Ico, sub_zero]
  exact Int.toNat_pow_of_nonneg (by decide) n

/-- The geometric sum `∑ n < ℓ, 2 ^ n * 2 ^ n` is smaller than `(2 ^ ℓ) ^ 2`. -/
private theorem sum_sq_lt (ℓ : ℕ) : ∑ n ∈ Finset.range ℓ, 2 ^ n * 2 ^ n < (2 ^ ℓ) ^ 2 := by
  induction ℓ with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ k ih =>
    calc ∑ n ∈ Finset.range (k + 1), 2 ^ n * 2 ^ n
        = ∑ n ∈ Finset.range k, 2 ^ n * 2 ^ n + 2 ^ k * 2 ^ k := Finset.sum_range_succ _ k
      _ < (2 ^ k) ^ 2 + 2 ^ k * 2 ^ k := Nat.add_lt_add_right ih _
      _ ≤ (2 ^ k) ^ 2 + 2 ^ k * 2 ^ k + 2 * (2 ^ k) ^ 2 := Nat.le_add_right _ _
      _ = (2 ^ (k + 1)) ^ 2 := by ring

/-- **Lemma 9** (arXiv:2606.18035v1, p. 7). For `L = 2^ℓ` and any offset, the total number of
rhombuses in the rhombus-tree (from `R₀` down to the tiles) is less than `L²`. -/
theorem solution (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) :
    (rhombusTree ℓ o).card < (2 ^ ℓ) ^ 2 := by
  unfold rhombusTree
  calc ((Finset.range ℓ).biUnion (fun n =>
          ((Finset.Ico (0 : ℤ) (2 ^ n)) ×ˢ (Finset.Ico (0 : ℤ) (2 ^ n))).image
            (fun ab => rhombusNodes ℓ o n ab.1 ab.2))).card
      ≤ ∑ n ∈ Finset.range ℓ,
          (((Finset.Ico (0 : ℤ) (2 ^ n)) ×ˢ (Finset.Ico (0 : ℤ) (2 ^ n))).image
            (fun ab => rhombusNodes ℓ o n ab.1 ab.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range ℓ,
          ((Finset.Ico (0 : ℤ) (2 ^ n)) ×ˢ (Finset.Ico (0 : ℤ) (2 ^ n))).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = ∑ n ∈ Finset.range ℓ, 2 ^ n * 2 ^ n :=
        Finset.sum_congr rfl (fun n _ => by rw [Finset.card_product, card_Ico_two_pow])
    _ < (2 ^ ℓ) ^ 2 := sum_sq_lt ℓ
