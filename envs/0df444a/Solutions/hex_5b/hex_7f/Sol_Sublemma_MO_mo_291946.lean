-- Prove2me | solution 1 for Sublemma.MO.mo_291946
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:37.957482+00:00
-- url     : https://prove2.me/submissions/ca97aed2-9e9b-48f5-9266-5bfe3c5bd76b

import Mathlib

set_option autoImplicit false

namespace am17_291946

lemma key (z : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) + (2 * z).choose z = 4 ^ z := by
  have h := Nat.sum_range_choose (2 * z)
  have hA : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) = ∑ i ∈ Finset.range z, (2 * z).choose i := by
    apply Finset.sum_nbij' (fun k => z - k) (fun i => z - i)
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro k hk; rfl
  have hB : ∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i
      = ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) := by
    apply Finset.sum_nbij' (fun i => i - z) (fun k => z + k)
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro k hk; omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      apply Nat.choose_symm_of_eq_add; omega
  have hs := Finset.sum_range_add_sum_Ico (fun i => (2 * z).choose i) (show z ≤ 2 * z + 1 by omega)
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hB, hA] at hs
  rw [h] at hs
  have : (4 : ℕ) ^ z = 2 ^ (2 * z) := by rw [pow_mul]; norm_num
  rw [this, ← hs, ← hA]; ring

end am17_291946

theorem solution : ∀ z : ℕ,
    (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) = (4 ^ z - ((2 * z).choose z : ℚ)) / 2 := by
  intro z
  have h := am17_291946.key z
  have h' : (2 : ℚ) * ∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ) + ((2 * z).choose z : ℚ) = 4 ^ z := by
    exact_mod_cast h
  linarith
