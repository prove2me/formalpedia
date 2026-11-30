-- Prove2me | solution 1 for CirclePackingConstants.card_le_of_integer_box_strip
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:24:14.008381+00:00
-- url     : https://prove2.me/submissions/b7c14d66-f788-4e3a-a7ce-e66a402d2bb3

import Mathlib
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace CirclePackingConstants

/-- A finite family of integer coordinates in one interval with minimum gap d
    has at most one label per interval of d consecutive integer coordinates. -/
theorem card_le_of_integer_strip_separation {ι : Type} (s : Finset ι)
    (y : ι → ℕ) (bottom top d : ℕ) (hd : 0 < d)
    (hbox : ∀ i ∈ s, bottom ≤ y i ∧ y i ≤ top)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (d : ℤ) ≤ |(y i : ℤ) - y j|) :
    s.card ≤ (top - bottom) / d + 1 := by
  classical
  let group (i : ι) := (y i - bottom) / d
  have hinj : Set.InjOn group (s : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have hdivi := Nat.mod_add_div (y i - bottom) d
    have hdivj := Nat.mod_add_div (y j - bottom) d
    have hmodi := Nat.mod_lt (y i - bottom) hd
    have hmodj := Nat.mod_lt (y j - bottom) hd
    change (y i - bottom) / d = (y j - bottom) / d at heq
    rw [heq] at hdivi
    have hbi := (hbox i hi).1
    have hbj := (hbox j hj).1
    have hdiff : |(y i : ℤ) - y j| < (d : ℤ) := by
      apply abs_lt.mpr
      constructor <;> omega
    exact (hsep i hi j hj hne).not_gt hdiff
  have hsubset : s.image group ⊆ Finset.range ((top - bottom) / d + 1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    have hle : y i - bottom ≤ top - bottom := Nat.sub_le_sub_right (hbox i hi).2 _
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_range] using Finset.card_le_card hsubset

/-- A strip of width w forces spacing in height whenever the two squared upper
    coordinate gaps at height d are at most the squared separation threshold. -/
private theorem count_box_strip {ι : Type} (s : Finset ι)
    (x y : ι → ℕ) (left right bottom top d threshold : ℕ) (hd : 0 < d)
    (hx : ∀ i ∈ s, left ≤ x i ∧ x i ≤ right)
    (hy : ∀ i ∈ s, bottom ≤ y i ∧ y i ≤ top)
    (hcut : (((right - left : ℕ) : ℤ) + 1) ^ 2 + (d : ℤ) ^ 2 ≤ (threshold : ℤ) ^ 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (threshold : ℤ) ^ 2 < (|(x i : ℤ) - x j| + 1) ^ 2 + (|(y i : ℤ) - y j| + 1) ^ 2) :
    s.card ≤ (top - bottom) / d + 1 := by
  apply card_le_of_integer_strip_separation s y bottom top d hd hy
  intro i hi j hj hne
  by_contra! hsmall
  obtain ⟨hil, hir⟩ := hx i hi
  obtain ⟨hjl, hjr⟩ := hx j hj
  have hdx : |(x i : ℤ) - x j| ≤ ((right - left : ℕ) : ℤ) := by
    apply abs_le.mpr
    constructor <;> omega
  have hdy : |(y i : ℤ) - y j| + 1 ≤ (d : ℤ) := by omega
  have hx2 : (|(x i : ℤ) - x j| + 1) ^ 2 ≤ (((right - left : ℕ) : ℤ) + 1) ^ 2 := by
    apply pow_le_pow_left₀
    · exact add_nonneg (abs_nonneg _) (by decide)
    · omega
  have hy2 : (|(y i : ℤ) - y j| + 1) ^ 2 ≤ (d : ℤ) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (by decide)) hdy 2
  exact (hsep i hi j hj hne).not_ge ((add_le_add hx2 hy2).trans hcut)

end CirclePackingConstants


theorem solution {ι : Type} (s : Finset ι)
    (x y : ι → ℕ) (left right bottom top d threshold : ℕ) (hd : 0 < d)
    (hx : ∀ i ∈ s, left ≤ x i ∧ x i ≤ right)
    (hy : ∀ i ∈ s, bottom ≤ y i ∧ y i ≤ top)
    (hcut : (((right - left : ℕ) : ℤ) + 1) ^ 2 + (d : ℤ) ^ 2 ≤ (threshold : ℤ) ^ 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (threshold : ℤ) ^ 2 < (|(x i : ℤ) - x j| + 1) ^ 2 + (|(y i : ℤ) - y j| + 1) ^ 2) :
    s.card ≤ (top - bottom) / d + 1 := CirclePackingConstants.count_box_strip (ι := ι) s x y left right bottom top d threshold hd hx hy hcut hsep
