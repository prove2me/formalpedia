-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.same_part_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:15.737397+00:00
-- url     : https://prove2.me/submissions/6e275df3-0a40-4ec2-9ee3-c1a74f14c7da

import Mathlib
set_option autoImplicit false
theorem solution (L s : ℕ) (hs : 0 < s) :
    ((Finset.range (L * s) ×ˢ Finset.range (L * s)).filter
        (fun x => x.1 ≠ x.2 ∧ x.1 / s = x.2 / s)).card = L * s * (s - 1) ∧
    L * (L * s * (s - 1)) ≤ (L * s) * (L * s - 1) := by
  have inner : ∀ u ∈ Finset.range (L * s),
      ((Finset.range (L * s)).filter (fun v => u ≠ v ∧ u / s = v / s)).card = s - 1 := by
    intro u hu
    rw [Finset.mem_range] at hu
    set q := u / s with hq
    have hqL : q < L := (Nat.div_lt_iff_lt_mul hs).mpr hu
    have hbound : (q + 1) * s ≤ L * s := Nat.mul_le_mul_right s hqL
    have hu1 : q * s ≤ u := Nat.div_mul_le_self u s
    have hu2 : u < (q + 1) * s := by
      have := Nat.lt_succ_self q
      exact (Nat.div_lt_iff_lt_mul hs).mp (by omega)
    have heq : (Finset.range (L * s)).filter (fun v => u ≠ v ∧ u / s = v / s) =
        (Finset.Ico (q * s) ((q + 1) * s)).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Ico]
      constructor
      · rintro ⟨hv, hne, hdiv⟩
        have h1 : q ≤ v / s := by omega
        have h2 : v / s < q + 1 := by omega
        exact ⟨fun h => hne h.symm, (Nat.le_div_iff_mul_le hs).mp h1,
          (Nat.div_lt_iff_lt_mul hs).mp h2⟩
      · rintro ⟨hne, h1, h2⟩
        have h1' : q ≤ v / s := (Nat.le_div_iff_mul_le hs).mpr h1
        have h2' : v / s < q + 1 := (Nat.div_lt_iff_lt_mul hs).mpr h2
        exact ⟨by omega, fun h => hne h.symm, by omega⟩
    rw [heq, Finset.card_erase_of_mem (by rw [Finset.mem_Ico]; exact ⟨hu1, hu2⟩),
      Nat.card_Ico]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  constructor
  · rw [Finset.card_filter, Finset.sum_product]
    simp only [← Finset.card_filter]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    · have h : L * (s - 1) ≤ L * s - 1 := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · omega
        · rw [Nat.mul_sub, Nat.mul_one]; omega
      calc L * (L * s * (s - 1)) = (L * s) * (L * (s - 1)) := by ring
        _ ≤ (L * s) * (L * s - 1) := Nat.mul_le_mul_left _ h
