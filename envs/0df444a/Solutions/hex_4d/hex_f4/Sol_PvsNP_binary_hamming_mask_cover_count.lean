-- Prove2me | solution 1 for PvsNP.binary_hamming_mask_cover_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:41:44.637371+00:00
-- url     : https://prove2.me/submissions/455d4000-2723-433c-885e-8f4dd12dad01

import Mathlib

set_option autoImplicit false

namespace PvsNP.HammingMaskCover

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The positions of the binary Hamming code are the nonzero syndromes. -/
abbrev Column (d : ℕ) := {v : Fin d → ZMod 2 // v ≠ 0}

abbrev Mask (d : ℕ) := Column d → ZMod 2

def syndrome {d : ℕ} (word : Mask d) : Fin d → ZMod 2 :=
  ∑ i, word i • i.val

theorem syndrome_add {d : ℕ} (x y : Mask d) :
    syndrome (x + y) = syndrome x + syndrome y := by
  simp only [syndrome, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem syndrome_sub {d : ℕ} (x y : Mask d) :
    syndrome (x - y) = syndrome x - syndrome y := by
  simp only [syndrome, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

def correction {d : ℕ} (v : Fin d → ZMod 2) : Mask d :=
  if h : v = 0 then 0 else Pi.single ⟨v, h⟩ 1

@[simp] theorem syndrome_correction {d : ℕ} (v : Fin d → ZMod 2) :
    syndrome (correction v) = v := by
  by_cases hv : v = 0
  · subst v
    simp [syndrome, correction]
  · let i : Column d := ⟨v, hv⟩
    let spike : Mask d := Pi.single i 1
    have localTerm (j : Column d) :
        spike j • j.val = if j = i then v else 0 := by
      by_cases equal : j = i
      · subst j
        simp [spike, i]
      · rw [if_neg equal]
        change (Pi.single i 1 : Mask d) j • j.val = 0
        rw [Pi.single_eq_of_ne equal, zero_smul]
    change syndrome (if h : v = 0 then 0 else Pi.single ⟨v, h⟩ 1) = v
    rw [dif_neg hv]
    change (∑ j, spike j • j.val) = v
    simp only [localTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Every mask can be corrected on at most one position to a zero-syndrome mask. -/
theorem exists_zero_syndrome_at_distance_le_one {d : ℕ} (word : Mask d) :
    ∃ x : Mask d, syndrome x = 0 ∧
      (Finset.univ.filter fun i => word i ≠ x i).card ≤ 1 := by
  let saved := word - correction (syndrome word)
  refine ⟨saved, by simp [saved, syndrome_sub], ?_⟩
  by_cases hz : syndrome word = 0
  · simp [saved, correction, hz]
  · let j : Column d := ⟨syndrome word, hz⟩
    have onlyOne : (Finset.univ.filter fun i => word i ≠ saved i) ⊆ {j} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      by_contra different
      apply hi.2
      change word i = word i - correction (syndrome word) i
      rw [correction, dif_neg hz, show (⟨syndrome word, hz⟩ : Column d) = j from rfl,
        Pi.single_eq_of_ne different, sub_zero]
    exact (Finset.card_le_card onlyOne).trans (by simp)

/-- The corrected word and its syndrome uniquely encode the original mask. -/
def syndromeDecomposition (d : ℕ) :
    Mask d ≃ (Fin d → ZMod 2) × {x : Mask d // syndrome x = 0} where
  toFun word := ⟨syndrome word, ⟨word - correction (syndrome word),
    by simp [syndrome_sub]⟩⟩
  invFun data := data.2.val + correction data.1
  left_inv word := by simp
  right_inv data := by
    rcases data with ⟨v, x, hx⟩
    have hs : syndrome (x + correction v) = v := by simp [syndrome_add, hx]
    apply Prod.ext
    · exact hs
    · apply Subtype.ext
      change x + correction v - correction (syndrome (x + correction v)) = x
      rw [hs, add_sub_cancel_right]

theorem kernel_card_times_syndromes (d : ℕ) :
    2 ^ d * Fintype.card {x : Mask d // syndrome x = 0} =
      2 ^ Fintype.card (Column d) := by
  simpa [ZMod.card] using (Fintype.card_congr (syndromeDecomposition d)).symm

/-- The Hamming mask dictionary has one code bit for each non-check position. -/
theorem kernel_card (d : ℕ) :
    Fintype.card {x : Mask d // syndrome x = 0} = 2 ^ (2 ^ d - 1 - d) := by
  have le : d ≤ 2 ^ d - 1 := Nat.le_sub_one_of_lt (Nat.lt_two_pow_self (n := d))
  have factor : (2 : ℕ) ^ (2 ^ d - 1) = 2 ^ d * 2 ^ (2 ^ d - 1 - d) := by
    rw [← pow_add, Nat.add_sub_of_le le]
  have counts := kernel_card_times_syndromes d
  simp [ZMod.card] at counts
  rw [factor] at counts
  exact Nat.eq_of_mul_eq_mul_left (by positivity) counts

end

end PvsNP.HammingMaskCover

theorem solution (d : ℕ) :
    let columns := {v : Fin d → ZMod 2 // v ≠ 0}
    let synd (x : columns → ZMod 2) : Fin d → ZMod 2 :=
      Finset.univ.sum (fun i : columns => x i • i.val)
    Fintype.card {x : columns → ZMod 2 // synd x = 0} = 2 ^ (2 ^ d - 1 - d) ∧
      (∀ word : columns → ZMod 2, ∃ x : columns → ZMod 2, synd x = 0 ∧
        (Finset.univ.filter fun i => word i ≠ x i).card ≤ 1) := by
  exact ⟨PvsNP.HammingMaskCover.kernel_card d, PvsNP.HammingMaskCover.exists_zero_syndrome_at_distance_le_one⟩

#print axioms solution
