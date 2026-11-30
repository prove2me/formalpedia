-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_7_groups
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:19.309465+00:00
-- url     : https://prove2.me/submissions/4da01d8f-6cc3-4c29-b509-4bd78c6d3176

import Mathlib

set_option autoImplicit false

open DihedralGroup

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (∀ i : ZMod m, sr i * sr i = 1 ∧ sr i ∉ Subgroup.zpowers (r 1 : DihedralGroup m)) ∧
    (Subgroup.zpowers (r 1 : DihedralGroup m)).index = 2 ∧
    (Subgroup.zpowers (r 1 : DihedralGroup m)).Normal ∧
    (Odd m → ∀ H : Subgroup (DihedralGroup m), H.index = 2 → H = Subgroup.zpowers (r 1)) ∧
    (Even m → ∀ i : ZMod m, r i * r i = 1 → r i ≠ 1 → i = ((m / 2 : ℕ) : ZMod m)) ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧
    ∀ H : Subgroup (alternatingGroup (Fin 5)), H.index ≠ 2 := by
  have : NeZero m := ⟨by omega⟩
  have hcardR : Nat.card (Subgroup.zpowers (r 1 : DihedralGroup m)) = m := by
    rw [Nat.card_zpowers, orderOf_r_one]
  have hidx : (Subgroup.zpowers (r 1 : DihedralGroup m)).index = 2 := by
    have h := (Subgroup.zpowers (r 1 : DihedralGroup m)).index_mul_card
    rw [hcardR, nat_card] at h
    have h' : (Subgroup.zpowers (r 1 : DihedralGroup m)).index * m = 2 * m := h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h'
  have hmemR : ∀ x, x ∈ Subgroup.zpowers (r 1 : DihedralGroup m) ↔ ∃ i, x = r i := by
    intro x
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod m), ?_⟩
      induction k using Int.induction_on with
      | zero => rw [zpow_zero, Int.cast_zero, one_def]
      | succ k ih => rw [zpow_add_one, ih, r_mul_r]; push_cast; rfl
      | pred k ih => rw [zpow_sub_one, ih, inv_r, r_mul_r]; push_cast; ring_nf
    · rintro ⟨i, rfl⟩
      refine ⟨(i.val : ℤ), ?_⟩
      rw [zpow_natCast, r_one_pow, ZMod.natCast_zmod_val]
  refine ⟨?_, hidx, Subgroup.normal_of_index_eq_two hidx, ?_, ?_, inferInstance, ?_⟩
  · intro i
    refine ⟨by rw [sr_mul_sr, sub_self, ← one_def], ?_⟩
    rw [hmemR]
    rintro ⟨j, h⟩
    cases h
  · intro hodd H hH
    symm
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]
      obtain ⟨k, hk⟩ := hodd
      have : (r 1 : DihedralGroup m) = r ((k + 1 : ℕ) : ZMod m) ^ 2 := by
        rw [sq, r_mul_r]
        congr 1
        have : ((2 * k + 1 : ℕ) : ZMod m) = 0 := by rw [← hk]; exact ZMod.natCast_self m
        push_cast at this ⊢
        linear_combination -this
      rw [this]
      exact Subgroup.sq_mem_of_index_two hH _
    · have := H.index_mul_card
      rw [hH, nat_card] at this
      rw [hcardR]; omega
  · intro hev i hi hne
    obtain ⟨k, hk⟩ := hev
    rw [r_mul_r, one_def] at hi
    have h2 : i + i = 0 := r.inj hi
    have hne0 : i ≠ 0 := by rintro rfl; exact hne (by rw [one_def])
    have hval : i = ((i.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val i).symm
    have hdvd : m ∣ 2 * i.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [← hval]; linear_combination h2
    have hlt := ZMod.val_lt i
    have hv0 : i.val ≠ 0 := by
      intro h0; apply hne0; rw [hval, h0]; simp
    have : i.val = k := by
      obtain ⟨t, ht⟩ := hdvd
      have ht1 : t = 1 := by
        rcases Nat.lt_or_ge t 2 with h | h
        · interval_cases t
          · simp at ht; exact absurd ht hne0
          · rfl
        · have : m * 2 ≤ m * t := Nat.mul_le_mul_left m h
          omega
      subst ht1; omega
    rw [hval, this, hk]
    congr 1; omega
  · intro H hH
    have hn := Subgroup.normal_of_index_eq_two hH
    rcases hn.eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.index_bot, nat_card_alternatingGroup] at hH
      simp [Nat.factorial] at hH
    · rw [h, Subgroup.index_top] at hH
      omega
