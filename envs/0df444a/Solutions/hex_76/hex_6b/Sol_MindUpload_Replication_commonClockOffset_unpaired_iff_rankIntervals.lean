-- Prove2me | solution 1 for MindUpload.Replication.commonClockOffset_unpaired_iff_rankIntervals
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T09:04:46.501209+00:00
-- url     : https://prove2.me/submissions/1e0c5a29-8ad8-44ee-a568-bcf5cf8a750d

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Group.Int
namespace MindUpload.Replication

theorem commonClockOffset_unpaired_iff_rankIntervals {n : ℕ}
    (first second : Fin n → ℤ) (hfirst : Monotone first) (hsecond : Monotone second)
    (early late offset : ℤ) :
    (∃ π : Equiv.Perm (Fin n), ∀ i,
      -early ≤ first i - second (π i) - offset ∧
      first i - second (π i) - offset ≤ late) ↔
    ∀ i, first i - second i - late ≤ offset ∧ offset ≤ first i - second i + early := by
  constructor
  · rintro ⟨π, hπ⟩ i
    constructor
    · -- some i' ≥ i maps to j ≤ i
      have : ∃ i', i ≤ i' ∧ π i' ≤ i := by
        by_contra hne
        have hall : ∀ i', i ≤ i' → i < π i' := fun i' h =>
          lt_of_not_ge (fun h2 => hne ⟨i', h, h2⟩)
        have hsub : (Finset.Ici i).image π ⊆ Finset.Ioi i := by
          intro j hj
          simp only [Finset.mem_image, Finset.mem_Ici] at hj
          obtain ⟨i', hi', rfl⟩ := hj
          simp only [Finset.mem_Ioi]; exact hall i' hi'
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ π.injective, Fin.card_Ici, Fin.card_Ioi] at hc
        have := i.isLt
        omega
      obtain ⟨i', h1, h2⟩ := this
      have a1 := (hπ i').2
      have a2 : first i ≤ first i' := hfirst h1
      have a3 : second (π i') ≤ second i := hsecond h2
      omega
    · have : ∃ i', i' ≤ i ∧ i ≤ π i' := by
        by_contra hne
        have hall : ∀ i', i' ≤ i → π i' < i := fun i' h =>
          lt_of_not_ge (fun h2 => hne ⟨i', h, h2⟩)
        have hsub : (Finset.Iic i).image π ⊆ Finset.Iio i := by
          intro j hj
          simp only [Finset.mem_image, Finset.mem_Iic] at hj
          obtain ⟨i', hi', rfl⟩ := hj
          simp only [Finset.mem_Iio]; exact hall i' hi'
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ π.injective, Fin.card_Iic, Fin.card_Iio] at hc
        omega
      obtain ⟨i', h1, h2⟩ := this
      have a1 := (hπ i').1
      have a2 : first i' ≤ first i := hfirst h1
      have a3 : second i ≤ second (π i') := hsecond h2
      omega
  · intro h
    refine ⟨Equiv.refl _, fun i => ?_⟩
    have := h i
    simp only [Equiv.refl_apply]
    omega
end MindUpload.Replication

open MindUpload.Replication in
theorem solution {n : ℕ}
    (first second : Fin n → ℤ) (hfirst : Monotone first) (hsecond : Monotone second)
    (early late offset : ℤ) :
    (∃ π : Equiv.Perm (Fin n), ∀ i,
      -early ≤ first i - second (π i) - offset ∧
      first i - second (π i) - offset ≤ late) ↔
    ∀ i, first i - second i - late ≤ offset ∧ offset ≤ first i - second i + early :=
  MindUpload.Replication.commonClockOffset_unpaired_iff_rankIntervals first second hfirst hsecond early late offset
