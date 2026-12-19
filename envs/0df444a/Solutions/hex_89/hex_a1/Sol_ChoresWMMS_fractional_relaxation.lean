-- Prove2me | solution 1 for ChoresWMMS.fractional_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:13:10.313892+00:00
-- url     : https://prove2.me/submissions/66854b32-25b2-41df-ba4b-1de9a68fad9f

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace FR

open Finset T4

theorem sum_items {β : Type} [AddCommMonoid β] {k : ℕ} (F : T4Item k → β) :
    ∑ x, F x = F (Sum.inl ()) + ∑ g : Fin (k - 1),
      ((∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), F (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), F (Sum.inr ⟨g, Sum.inr q⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type]

theorem card_M2 (k i : ℕ) (hi : 1 ≤ i) (hik : i + 1 ≤ k) :
    ((univ.filter (fun e : T4Item k => isM2 (i + 1) e = true)).card : ℝ) = ((2 : ℝ) ^ k) ^ i := by
  rw [card_filter, Nat.cast_sum, sum_items]
  simp only [isM2, Bool.false_eq_true, if_false, Nat.cast_zero, sum_const_zero, zero_add,
    decide_eq_true_eq]
  set g0 : Fin (k - 1) := ⟨i - 1, by omega⟩
  rw [Finset.sum_eq_single g0]
  · have : g0.val + 2 = i + 1 := by simp [g0]; omega
    simp only [this, if_true, Nat.cast_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [show g0.val + 1 = i by simp [g0]; omega]
    push_cast; ring
  · intro g _ hg
    have : g.val + 2 ≠ i + 1 := by
      intro h; apply hg; apply Fin.ext; simp [g0]; omega
    simp [this]
  · intro h; exact absurd (mem_univ g0) h

end FR
end ChoresWMMS

open ChoresWMMS ChoresWMMS.FR Finset in
theorem solution :
    (∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] (I : Instance N M) (A : M → N),
      ∃ X : FractionalAllocation N M, (∀ a e, X.f a e = if A e = a then 1 else 0) ∧
        ∀ a, fracCost I X a = I.cost a (bundle A a)) ∧
    (∀ (k i : ℕ), 1 ≤ i → i + 1 ≤ k → ∀ X : FractionalAllocation (T4Agent k) (T4Item k),
      0 ≤ betaShare k X i ∧ betaShare k X i ≤ 1) := by
  refine ⟨?_, ?_⟩
  · intro N M _ _ _ I A
    refine ⟨⟨fun a e => if A e = a then 1 else 0, ?_, ?_, ?_⟩, fun a e => rfl, ?_⟩
    · intro a e; split_ifs <;> norm_num
    · intro a e; split_ifs <;> norm_num
    · intro e; simp
    · intro a
      unfold fracCost Instance.cost bundle
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_filter]

  · intro k i hi hik X
    have hD : (0 : ℝ) < ((2 : ℝ) ^ k) ^ i := by positivity
    unfold betaShare
    refine ⟨div_nonneg (sum_nonneg fun a _ => sum_nonneg fun e _ => X.nonneg a e) hD.le, ?_⟩
    rw [div_le_one hD, ← card_M2 k i hi hik, sum_comm]
    have : ∀ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (i + 1) e = true),
        ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = i), X.f a e ≤ 1 := by
      intro e _
      rw [← X.sum_one e]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => X.nonneg a e)
    calc _ ≤ ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (i + 1) e = true), (1 : ℝ) :=
          sum_le_sum this
      _ = _ := by simp
