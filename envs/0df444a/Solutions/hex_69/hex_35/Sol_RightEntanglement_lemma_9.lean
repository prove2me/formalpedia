-- Prove2me | solution 1 for RightEntanglement.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-17T09:51:54.605494+00:00
-- url     : https://prove2.me/submissions/5e1bf443-51f4-41d2-9737-05e675e9310b

import Mathlib
import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps

open RightEntanglement
open ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

/- Lemma 9 (component matching), arXiv:2610.06512v1, p. 17. -/

namespace P2MHole01_80d7f1b2
universe u_2 u_1
theorem solution {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℂ H]
  [inst_2 : CompleteSpace H] {α : Type u_2} [inst_3 : Fintype α] (E : α → H →L[ℂ] H) (S : Finset α)
  (hE : ∀ a ∈ S, (E a).IsPositive) : IsSelfAdjoint (∑ a ∈ S, E a) := by
  -- Each effect E a (for a ∈ S) is positive, hence self-adjoint.
  have hsa (a : α) (ha : a ∈ S) : IsSelfAdjoint (E a) :=
    (hE a ha).isSelfAdjoint
  -- A sum is self-adjoint iff `star` of the sum is the sum; `star` is additive over
  -- finite sums, and each summand is fixed by `star`.
  show star (∑ a ∈ S, E a) = ∑ a ∈ S, E a
  rw [star_sum]
  apply Finset.sum_congr
  · rfl
  · intro a ha
    exact hsa a ha
end P2MHole01_80d7f1b2

-- A finite sum of positive bounded operators is self-adjoint (each summand is).
theorem sum_of_pos_selfadjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : Type*} [Fintype α] (E : α → H →L[ℂ] H) (S : Finset α)
    (hE : ∀ a ∈ S, (E a).IsPositive) :
    IsSelfAdjoint (∑ a ∈ S, E a) := by
  (first | exact P2MHole01_80d7f1b2.solution E S hE | (apply P2MHole01_80d7f1b2.solution <;> assumption))

namespace P2MHole02_4988733a
universe u_3 u_2 u_1
open scoped Classical

theorem solution {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] {α : Type u_2} {β : Type u_3} [inst_3 : Fintype α]
  [inst_4 : Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H) (hF : IsPOVMOp F) (S : Finset α) (T : Finset β)
  (h : ∀ (a : α) (b : β), a ∈ S ∧ b ∉ T ∨ a ∉ S ∧ b ∈ T → E a * F b = (0 : H →L[ℂ] H)) :
  (∑ a ∈ S, E a) * ∑ b ∈ T, F b = ∑ a ∈ S, E a := by
  have hd : Disjoint T (Tᶜ : Finset β) := by
    intro x hx₁ hx₂ y hy
    exact absurd (hx₁ hy) (Finset.mem_compl.mp (hx₂ hy))
  have hsumT : (∑ b ∈ T, F b : H →L[ℂ] H) + ∑ b ∈ Tᶜ, F b = ∑ b : β, F b := by
    rw [← Finset.sum_union hd,
        show (∑ b ∈ T ∪ Tᶜ, F b : H →L[ℂ] H) = ∑ b ∈ Finset.univ, F b from by rw [Finset.union_compl T]]
  have hzero : (∑ a ∈ S, E a : H →L[ℂ] H) * ∑ b ∈ Tᶜ, F b = 0 := by
    rw [Finset.sum_mul]
    have hS : ∀ a ∈ S, E a * (∑ b ∈ Tᶜ, F b : H →L[ℂ] H) = 0 := fun a ha => by
      rw [Finset.mul_sum,
          Finset.sum_congr rfl (fun b hbT => h a b (Or.inl ⟨ha, Finset.mem_compl.mp hbT⟩)),
          Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun a ha => hS a ha), Finset.sum_const_zero]
  calc (∑ a ∈ S, E a : H →L[ℂ] H) * ∑ b ∈ T, F b
      = (∑ a ∈ S, E a) * ∑ b ∈ T, F b + 0 := by rw [add_zero]
    _ = (∑ a ∈ S, E a) * ∑ b ∈ T, F b + (∑ a ∈ S, E a) * ∑ b ∈ Tᶜ, F b := by rw [hzero]
    _ = (∑ a ∈ S, E a) * (∑ b ∈ T, F b + ∑ b ∈ Tᶜ, F b) := by rw [mul_add]
    _ = (∑ a ∈ S, E a) * (∑ b : β, F b) := by rw [← hsumT]
    _ = (∑ a ∈ S, E a) * 1 := by rw [hF.2]
    _ = ∑ a ∈ S, E a := by rw [mul_one]
end P2MHole02_4988733a

-- riskiest
-- P * Q = P: insert 1 = ∑_b F b into the right factor; every mixed term E a * F b with
-- a ∈ S, b ∉ T vanishes by the cross-zero hypothesis.
theorem cross_zero_PQ_eq_P {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α β : Type*} [Fintype α] [Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H)
    (hF : IsPOVMOp F) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * F b = 0) :
    (∑ a ∈ S, E a) * ∑ b ∈ T, F b = ∑ a ∈ S, E a := by
  (first | exact P2MHole02_4988733a.solution E F hF S T h | (apply P2MHole02_4988733a.solution <;> assumption))

namespace P2MHole03_2fff6439
universe u_3 u_2 u_1
open Classical

theorem solution {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℂ H] [inst_2 : CompleteSpace H] {α : Type u_2} {β : Type u_3} [inst_3 : Fintype α]
  [inst_4 : Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H) (hE : IsPOVMOp E) (S : Finset α) (T : Finset β)
  (h : ∀ (a : α) (b : β), a ∈ S ∧ b ∉ T ∨ a ∉ S ∧ b ∈ T → E a * F b = (0 : H →L[ℂ] H)) :
  ∑ b ∈ T, F b = (∑ a ∈ S, E a) * ∑ b ∈ T, F b := by
  have hS : ∑ a ∈ S, E a = 1 - ∑ a ∉ S, E a := by
    have hsplit : ∑ a ∉ S, E a + ∑ a ∈ S, E a = ∑ a : α, E a :=
      Finset.sum_sdiff (Finset.subset_univ S)
    have hsum1 : ∑ a ∉ S, E a + ∑ a ∈ S, E a = 1 := by
      simpa [hE.2] using hsplit
    rw [eq_sub_iff_add_eq, add_comm]
    exact hsum1
  have hT0 : (∑ a ∉ S, E a) * ∑ b ∈ T, F b = (0 : H →L[ℂ] H) := by
    have hdist : (∑ a ∉ S, E a) * ∑ b ∈ T, F b = ∑ a ∉ S, (E a * ∑ b ∈ T, F b) :=
      Finset.sum_mul (Finset.univ \ S) E (∑ b ∈ T, F b)
    rw [hdist]
    apply Finset.sum_eq_zero
    intro a ha
    have ha' : a ∉ S := Finset.mem_compl.mp ha
    rw [Finset.mul_sum T F (E a)]
    apply Finset.sum_eq_zero
    intro b hb
    exact h a b (Or.inr ⟨ha', hb⟩)
  have hgoal : (∑ a ∈ S, E a) * ∑ b ∈ T, F b = ∑ b ∈ T, F b := by
    calc
      (∑ a ∈ S, E a) * ∑ b ∈ T, F b = (1 - ∑ a ∉ S, E a) * ∑ b ∈ T, F b := by rw [hS]
      _ = 1 * ∑ b ∈ T, F b - (∑ a ∉ S, E a) * ∑ b ∈ T, F b := by rw [sub_mul]
      _ = 1 * ∑ b ∈ T, F b := by rw [hT0, sub_zero]
      _ = ∑ b ∈ T, F b := by rw [one_mul]
  exact hgoal.symm
end P2MHole03_2fff6439

-- Symmetric: P * Q = Q, inserting 1 = ∑_a E a into the left factor.
theorem cross_zero_PQ_eq_Q {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α β : Type*} [Fintype α] [Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H)
    (hE : IsPOVMOp E) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * F b = 0) :
    ∑ b ∈ T, F b = (∑ a ∈ S, E a) * ∑ b ∈ T, F b := by
  (first | exact P2MHole03_2fff6439.solution E F hE S T h | (apply P2MHole03_2fff6439.solution <;> assumption))

/-- Lemma 9 (component matching), arXiv:2610.06512v1, p. 17. Let `{E_α}_{α ∈ A}` and
`{F_β}_{β ∈ B}` be POVMs on the same (arbitrary, possibly infinite-dimensional) complex Hilbert
space and `S ⊆ A`, `T ⊆ B`. If `E_α F_β = 0` whenever `α ∈ S, β ∉ T` or `α ∉ S, β ∈ T`, then
`∑_{α ∈ S} E_α = ∑_{β ∈ T} F_β =: P` and `P` is a projection. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α β : Type*} [Fintype α] [Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H)
    (hE : IsPOVMOp E) (hF : IsPOVMOp F) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * F b = 0) :
    ∑ a ∈ S, E a = ∑ b ∈ T, F b ∧ IsStarProjection (∑ a ∈ S, E a) := by
  set P := ∑ a ∈ S, E a with hP
  set Q := ∑ b ∈ T, F b with hQ
  have hPQ_P : P * Q = P := cross_zero_PQ_eq_P E F hF S T h
  have hPQ_Q : Q = P * Q := cross_zero_PQ_eq_Q E F hE S T h
  have heq : P = Q := hPQ_P.symm.trans hPQ_Q.symm
  have hid : P * P = P := by
    calc
      P * P = P * Q := congr_arg (fun X => P * X) heq
      _ = P := hPQ_P
  have hsa : IsSelfAdjoint P := sum_of_pos_selfadjoint E S (fun a ha => (hE.1 a))
  exact ⟨heq, ⟨hid, hsa⟩⟩
