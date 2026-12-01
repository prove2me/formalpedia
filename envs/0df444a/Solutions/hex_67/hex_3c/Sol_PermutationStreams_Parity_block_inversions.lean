-- Prove2me | solution 1 for PermutationStreams.Parity.block_inversions
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T21:07:50.09967+00:00
-- url     : https://prove2.me/submissions/3d260d52-26d8-4fdf-9aab-35077f64cc91

import Definitions.hex_43.hex_38.Def_PermutationStreams_Parity_SignProblem

namespace PermutationStreams.Parity

theorem bi_bs (m : ℕ) (x y z : Fin m → Fin 3) (b : Fin 3) (i : Fin m) :
    blockStream m x y z (finProdFinEquiv (b, i)) = 3 * i.val + (tripleSeq (x i, y i, z i) b).val := by
  have hm : 0 < m := i.pos
  have h1 : (i.val + m * b.val) % m = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have h2 : (i.val + m * b.val) / m = b.val := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
  unfold blockStream
  simp only [finProdFinEquiv_apply_val, h1, h2, Fin.eta]
  fin_cases b <;> simp [tripleSeq]

theorem bi_cond (m : ℕ) (W : Fin 3 → Fin m → Fin 3) (b1 b2 : Fin 3) (i1 i2 : Fin m) :
    (i1.val + m * b1.val < i2.val + m * b2.val ∧
      3 * i2.val + (W b2 i2).val < 3 * i1.val + (W b1 i1).val) ↔
    ((b1 < b2 ∧ i2 < i1) ∨ (b1 < b2 ∧ i1 = i2 ∧ W b2 i1 < W b1 i1)) := by
  by_cases hi : i1 = i2
  · subst hi
    simp only [Fin.lt_def, lt_irrefl, and_false, true_and, false_or]
    have := (W b1 i1).isLt; have := (W b2 i1).isLt; have := b1.isLt; have := b2.isLt
    have := i1.isLt
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      by_contra hc
      have : m * b2.val ≤ m * b1.val := Nat.mul_le_mul_left _ (by omega)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      have : m * b1.val + m ≤ m * b2.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
      omega
  · have hi' : i1.val ≠ i2.val := fun h => hi (Fin.ext h)
    simp only [Fin.lt_def, hi, false_and, and_false, or_false]
    have := (W b1 i1).isLt; have := (W b2 i2).isLt; have := b1.isLt; have := b2.isLt
    have := i1.isLt; have := i2.isLt
    constructor
    · rintro ⟨h1, h2⟩
      have hlt : i2.val < i1.val := by omega
      refine ⟨?_, hlt⟩
      by_contra hc
      have : m * b2.val ≤ m * b1.val := Nat.mul_le_mul_left _ (by omega)
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      have : m * b1.val + m ≤ m * b2.val := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
      omega

theorem bi_T (m : ℕ) : (∑ i1 : Fin m, ∑ i2 : Fin m, if i2 < i1 then 1 else 0) = m.choose 2 := by
  have h : ∀ i1 : Fin m, (∑ i2 : Fin m, if i2 < i1 then 1 else 0) = i1.val := by
    intro i1
    rw [Finset.sum_boole]
    have : Finset.univ.filter (fun x : Fin m => x < i1) = Finset.Iio i1 := by ext; simp
    simp only [this, Fin.card_Iio, Nat.cast_id]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m]
  have := Finset.sum_range_id_mul_two m
  rw [Nat.choose_two_right]
  omega


theorem bi_inv (m : ℕ) (x y z : Fin m → Fin 3) :
    inv (blockStream m x y z) = 3 * m.choose 2 + ∑ i, inv (tripleSeq (x i, y i, z i)) := by
  let W : Fin 3 → Fin m → Fin 3 := fun b i => tripleSeq (x i, y i, z i) b
  let e : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv
  unfold inv
  rw [Finset.card_filter]
  rw [← Fintype.sum_equiv (e.prodCongr e)
    (fun p => if (e p.1 < e p.2 ∧ blockStream m x y z (e p.2) < blockStream m x y z (e p.1))
      then 1 else 0) _ (fun _ => rfl)]
  have key : ∀ p : (Fin 3 × Fin m) × (Fin 3 × Fin m),
      (if (e p.1 < e p.2 ∧ blockStream m x y z (e p.2) < blockStream m x y z (e p.1)) then 1 else 0)
      = (if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then 1 else 0)
        + (if p.1.1 < p.2.1 ∧ p.1.2 = p.2.2 ∧ W p.2.1 p.1.2 < W p.1.1 p.1.2 then 1 else 0) := by
    rintro ⟨⟨b1, i1⟩, ⟨b2, i2⟩⟩
    have h := bi_cond m W b1 b2 i1 i2
    have e1 : (e (b1, i1) < e (b2, i2)) ↔ i1.val + m * b1.val < i2.val + m * b2.val := by
      rw [Fin.lt_def]; simp [e, finProdFinEquiv_apply_val]
    have hc : (e (b1, i1) < e (b2, i2) ∧
        blockStream m x y z (e (b2, i2)) < blockStream m x y z (e (b1, i1))) ↔
        ((b1 < b2 ∧ i2 < i1) ∨ (b1 < b2 ∧ i1 = i2 ∧ W b2 i1 < W b1 i1)) := by
      rw [e1, bi_bs, bi_bs]; exact h
    simp only [hc]
    by_cases hA : b1 < b2 ∧ i2 < i1
    · have hB : ¬ (b1 < b2 ∧ i1 = i2 ∧ W b2 i1 < W b1 i1) := by
        rintro ⟨_, rfl, _⟩; exact lt_irrefl _ hA.2
      rw [if_pos (Or.inl hA), if_pos hA, if_neg hB]
    · by_cases hB : b1 < b2 ∧ i1 = i2 ∧ W b2 i1 < W b1 i1
      · rw [if_pos (Or.inr hB), if_neg hA, if_pos hB]
      · rw [if_neg (by tauto), if_neg hA, if_neg hB]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  · calc (∑ p : (Fin 3 × Fin m) × (Fin 3 × Fin m), if p.1.1 < p.2.1 ∧ p.2.2 < p.1.2 then 1 else 0)
        = ∑ b1 : Fin 3, ∑ i1 : Fin m, ∑ b2 : Fin 3, ∑ i2 : Fin m,
            (if b1 < b2 then 1 else 0) * (if i2 < i1 then 1 else 0) := by
          simp only [Fintype.sum_prod_type, ite_zero_mul_ite_zero, mul_one]
      _ = (∑ b1 : Fin 3, ∑ b2 : Fin 3, if b1 < b2 then 1 else 0) *
            (∑ i1 : Fin m, ∑ i2 : Fin m, if i2 < i1 then 1 else 0) := by
          rw [Finset.sum_mul_sum]; simp only [Finset.sum_mul_sum]
      _ = 3 * m.choose 2 := by rw [bi_T]; rfl
  · simp only [Fintype.sum_prod_type]
    have inner : ∀ (b1 : Fin 3) (i1 : Fin m) (b2 : Fin 3),
        (∑ i2 : Fin m, if b1 < b2 ∧ i1 = i2 ∧ W b2 i1 < W b1 i1 then 1 else 0)
        = if b1 < b2 ∧ W b2 i1 < W b1 i1 then 1 else 0 := by
      intro b1 i1 b2
      rw [Finset.sum_eq_single i1]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    simp only [inner]
    rw [Finset.sum_comm]
    simp only [Finset.card_filter, Fintype.sum_prod_type]
    rfl

end PermutationStreams.Parity

open PermutationStreams.Parity

theorem solution (m : ℕ) (x y z : Fin m → Fin 3) (h : Promised m x y z) :
    inv (blockStream m x y z) = 3 * m.choose 2 + ∑ i, inv (tripleSeq (x i, y i, z i)) ∧
    sgnSeq (blockStream m x y z) = (-1) ^ (3 * m.choose 2) * fm m x y z := by
  have hi := bi_inv m x y z
  refine ⟨hi, ?_⟩
  unfold sgnSeq fm eps sgnSeq
  rw [hi, pow_add, Finset.prod_pow_eq_pow_sum]

