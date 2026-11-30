-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_8_even_dihedral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:28.080764+00:00
-- url     : https://prove2.me/submissions/40e24c8e-1eb2-4df4-8281-51179e31340d

import Mathlib

set_option autoImplicit false

theorem solution
    (k : ℕ) (hk : 1 ≤ k) (j : ZMod (2 * k)) :
    (DihedralGroup.r (k : ZMod (2 * k)) * DihedralGroup.sr j = DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) ∧
    ((DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) * DihedralGroup.sr j =
      DihedralGroup.sr j * (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)))) ∧
    DihedralGroup.r (k : ZMod (2 * k)) ≠ DihedralGroup.sr j ∧
    DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)) ≠ DihedralGroup.sr j ∧
    DihedralGroup.r (k : ZMod (2 * k)) ^ 2 = 1 ∧
    (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k))) ^ 2 = 1 ∧
    (∀ G : Subgroup (DihedralGroup (2 * k)), G.index = 2 → DihedralGroup.sr j ∉ G →
      Xor (DihedralGroup.r (k : ZMod (2 * k)) ∈ G)
        (DihedralGroup.sr j * DihedralGroup.r (k : ZMod (2 * k)) ∈ G)) := by
  have h2k : ((2 * k : ℕ) : ZMod (2 * k)) = 0 := ZMod.natCast_self _
  have hkk : (k : ZMod (2 * k)) + k = 0 := by
    rw [← Nat.cast_add, ← two_mul]; exact h2k
  have hneg : -(k : ZMod (2 * k)) = k := by
    rw [neg_eq_iff_add_eq_zero]; exact hkk
  have hk0 : (k : ZMod (2 * k)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1; rw [sub_eq_add_neg, hneg]
  · simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1
    have : j - (j + (k : ZMod (2 * k))) = -(k : ZMod (2 * k)) := by ring
    rw [this, hneg]; ring
  · intro h; cases h
  · simp only [DihedralGroup.sr_mul_r]
    intro h
    have := DihedralGroup.sr.inj h
    apply hk0; linear_combination this
  · rw [pow_two, DihedralGroup.r_mul_r, hkk, ← DihedralGroup.one_def]
  · rw [pow_two]; simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    rw [sub_self, ← DihedralGroup.one_def]
  · intro G hG hz
    have hm := Subgroup.mul_mem_iff_of_index_two hG (a := DihedralGroup.sr j)
      (b := DihedralGroup.r (k : ZMod (2 * k)))
    by_cases hr : DihedralGroup.r (k : ZMod (2 * k)) ∈ G
    · exact Or.inl ⟨hr, fun h => hz (hm.1 h |>.2 hr)⟩
    · exact Or.inr ⟨hm.2 ⟨fun h => absurd h hz, fun h => absurd h hr⟩, hr⟩
