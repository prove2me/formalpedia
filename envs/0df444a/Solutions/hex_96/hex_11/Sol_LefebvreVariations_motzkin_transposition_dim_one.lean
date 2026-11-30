-- Prove2me | solution 1 for LefebvreVariations.motzkin_transposition_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:07:51.840598+00:00
-- url     : https://prove2.me/submissions/63733bc5-4bba-43bb-b37c-3c549b7a8d3d

import Mathlib


namespace MotzkinLineAux

/-- The real-number core: if `t = -α₀` does not solve system 1, an explicit `z` solves system 2. -/
theorem real_alt {a b c : ℕ} (ha : 0 < a) (α : Fin a → ℝ) (β : Fin b → ℝ) (γ : Fin c → ℝ) :
    (∃ t : ℝ, (∀ i, t * α i < 0) ∧ (∀ i, t * β i ≤ 0) ∧ ∀ i, t * γ i = 0) ∨
    (∃ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ) (z₃ : Fin c → ℝ),
      ∑ i, z₁ i * α i + ∑ i, z₂ i * β i + ∑ i, z₃ i * γ i = 0 ∧
      (∀ i, 0 ≤ z₁ i) ∧ z₁ ≠ 0 ∧ ∀ i, 0 ≤ z₂ i) := by
  set i₀ : Fin a := ⟨0, ha⟩
  by_cases h0 : α i₀ = 0
  · right
    refine ⟨Pi.single i₀ 1, 0, 0, ?_, ?_, ?_, ?_⟩
    · simp [Pi.single_apply, h0]
    · intro i; by_cases h : i = i₀ <;> simp [Pi.single_apply, h]
    · intro h; have := congrFun h i₀; simp at this
    · intro i; simp
  by_cases hA : ∀ i, -α i₀ * α i < 0
  · by_cases hB : ∀ k, -α i₀ * β k ≤ 0
    · by_cases hC : ∀ k, -α i₀ * γ k = 0
      · exact Or.inl ⟨-α i₀, hA, hB, hC⟩
      · right
        push Not at hC
        obtain ⟨k, hk⟩ := hC
        have hg : γ k ≠ 0 := fun h => hk (by simp [h])
        refine ⟨Pi.single i₀ 1, 0, Pi.single k (-α i₀ / γ k), ?_, ?_, ?_, ?_⟩
        · simp [Pi.single_apply]; field_simp; ring
        · intro i; by_cases h : i = i₀ <;> simp [Pi.single_apply, h]
        · intro h; have := congrFun h i₀; simp at this
        · intro i; simp
    · right
      push Not at hB
      obtain ⟨k, hk⟩ := hB
      have hle : α i₀ * β k ≤ 0 := by nlinarith
      have hb : β k ≠ 0 := fun h => by simp [h] at hk
      refine ⟨Pi.single i₀ |β k|, Pi.single k |α i₀|, 0, ?_, ?_, ?_, ?_⟩
      · simp [Pi.single_apply]
        rcases le_or_gt 0 (α i₀) with h1 | h1 <;> rcases le_or_gt 0 (β k) with h2 | h2 <;>
          simp [abs_of_nonneg, abs_of_neg, h1, h2] <;> nlinarith
      · intro i; by_cases h : i = i₀ <;> simp [Pi.single_apply, h]
      · intro h; have := congrFun h i₀; simp [hb] at this
      · intro i; by_cases h : i = k <;> simp [Pi.single_apply, h]
  · right
    push Not at hA
    obtain ⟨j, hj⟩ := hA
    have hle : α i₀ * α j ≤ 0 := by nlinarith
    refine ⟨Pi.single i₀ |α j| + Pi.single j |α i₀|, 0, 0, ?_, ?_, ?_, ?_⟩
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
      rcases le_or_gt 0 (α i₀) with h1 | h1 <;> rcases le_or_gt 0 (α j) with h2 | h2 <;>
        simp [abs_of_nonneg, abs_of_neg, h1, h2] <;> nlinarith
    · intro i
      exact add_nonneg (by by_cases h : i = i₀ <;> simp [Pi.single_apply, h])
        (by by_cases h : i = j <;> simp [Pi.single_apply, h])
    · intro h
      have := congrFun h j
      have hpos : 0 < |α i₀| := abs_pos.mpr h0
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
      have : 0 ≤ (Pi.single i₀ |α j| : Fin a → ℝ) j := by
        by_cases h' : j = i₀ <;> simp [Pi.single_apply, h']
      linarith
    · intro i; simp

end MotzkinLineAux

open MotzkinLineAux in
theorem solution {a b c : ℕ} (ha : 0 < a)
    (A : Fin a → EuclideanSpace ℝ (Fin 1)) (B : Fin b → EuclideanSpace ℝ (Fin 1))
    (C : Fin c → EuclideanSpace ℝ (Fin 1)) :
    Xor
      (∃ y : EuclideanSpace ℝ (Fin 1),
        (∀ i, inner ℝ y (A i) < 0) ∧ (∀ i, inner ℝ y (B i) ≤ 0) ∧ ∀ i, inner ℝ y (C i) = 0)
      (∃ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ) (z₃ : Fin c → ℝ),
        ∑ i, z₁ i • A i + ∑ i, z₂ i • B i + ∑ i, z₃ i • C i = 0 ∧
        (∀ i, 0 ≤ z₁ i) ∧ z₁ ≠ 0 ∧ ∀ i, 0 ≤ z₂ i) := by
  have hinner : ∀ y v : EuclideanSpace ℝ (Fin 1), inner ℝ y v = y 0 * v 0 := by
    intro y v; simp [PiLp.inner_apply]; ring
  -- not both: pair the sum identity with `y`
  have hnot : ∀ y : EuclideanSpace ℝ (Fin 1),
      ((∀ i, inner ℝ y (A i) < 0) ∧ (∀ i, inner ℝ y (B i) ≤ 0) ∧ ∀ i, inner ℝ y (C i) = 0) →
      ¬ ∃ (z₁ : Fin a → ℝ) (z₂ : Fin b → ℝ) (z₃ : Fin c → ℝ),
        ∑ i, z₁ i • A i + ∑ i, z₂ i • B i + ∑ i, z₃ i • C i = 0 ∧
        (∀ i, 0 ≤ z₁ i) ∧ z₁ ≠ 0 ∧ ∀ i, 0 ≤ z₂ i := by
    rintro y ⟨hA, hB, hC⟩ ⟨z₁, z₂, z₃, hsum, h1, h1ne, h2⟩
    have := congrArg (inner ℝ y) hsum
    simp only [inner_add_right, inner_sum, inner_smul_right, inner_zero_right, hC,
      mul_zero, Finset.sum_const_zero, add_zero] at this
    obtain ⟨j, hj⟩ : ∃ j, z₁ j ≠ 0 := by
      by_contra h; push Not at h; exact h1ne (funext h)
    have hlt : ∑ i, z₁ i * inner ℝ y (A i) < 0 := by
      apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h1 i) (hA i).le)
      exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg (lt_of_le_of_ne (h1 j) (Ne.symm hj)) (hA j)⟩
    have hle : ∑ i, z₂ i * inner ℝ y (B i) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (h2 i) (hB i))
    linarith
  rcases real_alt ha (fun i => A i 0) (fun i => B i 0) (fun i => C i 0) with
    ⟨t, hA, hB, hC⟩ | ⟨z₁, z₂, z₃, hsum, h1, h1ne, h2⟩
  · let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    have hy : y 0 = t := by simp [y]
    have h1 : (∀ i, inner ℝ y (A i) < 0) ∧ (∀ i, inner ℝ y (B i) ≤ 0) ∧ ∀ i, inner ℝ y (C i) = 0 :=
      ⟨fun i => by rw [hinner, hy]; exact hA i, fun i => by rw [hinner, hy]; exact hB i,
        fun i => by rw [hinner, hy]; exact hC i⟩
    exact Or.inl ⟨⟨y, h1⟩, hnot y h1⟩
  · refine Or.inr ⟨⟨z₁, z₂, z₃, ?_, h1, h1ne, h2⟩, fun ⟨y, hy⟩ => hnot y hy ⟨z₁, z₂, z₃, ?_, h1, h1ne, h2⟩⟩ <;>
    · ext i; fin_cases i; simpa using hsum
