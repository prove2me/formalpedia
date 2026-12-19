-- Prove2me | solution 1 for ChoresWMMS.lemma_2_gi_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:47:26.712416+00:00
-- url     : https://prove2.me/submissions/5502148a-cbb6-4257-a0bc-d1e6a690b857

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace GIT

open Finset T4

theorem key (a b c e : ℕ) (h : a + e = c + b) : (2 : ℝ) ^ a / 2 ^ b = 2 ^ c / 2 ^ e := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add, h]

theorem rhs_eq (k i d : ℕ) (hi : 2 ≤ i) :
    (2 : ℝ) ^ d * (2 * weight k i) = 2 ^ (d + 1 + (i - 2)) / 2 ^ (k * (i - 1)) := by
  simp only [weight, show i ≠ 1 by omega, if_false]
  rw [pow_add, pow_add, ← pow_mul]; ring

theorem divides_one (k i : ℕ) (hk : 2 ≤ k) (hi : 2 ≤ i) :
    weight k 1 = 2 ^ ((k - 1) * (i - 1)) * (2 * weight k i) := by
  rw [rhs_eq k i _ hi]
  have h1 : weight k 1 = (2 : ℝ) ^ 0 / 2 ^ 0 := by simp [weight]
  rw [h1]
  apply key
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 2 := ⟨i - 2, by omega⟩
  simp only [show c + 2 - 1 = c + 1 by omega, show t + 2 - 1 = t + 1 by omega,
    show t + 2 - 2 = t by omega]
  ring

theorem divides_ge (k i j : ℕ) (hk : 2 ≤ k) (hj : 2 ≤ j) (hji : j < i) :
    weight k j = 2 ^ ((k - 1) * (i - j) - 1) * (2 * weight k i) := by
  rw [rhs_eq k i _ (by omega)]
  have h1 : weight k j = (2 : ℝ) ^ (j - 2) / 2 ^ (k * (j - 1)) := by
    simp only [weight, show j ≠ 1 by omega, if_false]; rw [← pow_mul]
  rw [h1]
  apply key
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, i = t + 2 + 1 + s := ⟨i - (t + 3), by omega⟩
  have e1 : (c + 2 - 1) * (t + 2 + 1 + s - (t + 2)) - 1 = c * s + c + s := by
    rw [show c + 2 - 1 = c + 1 by omega, show t + 2 + 1 + s - (t + 2) = s + 1 by omega]
    rw [show (c + 1) * (s + 1) = (c * s + c + s) + 1 by ring]; omega
  rw [e1]
  simp only [show t + 2 - 2 = t by omega, show t + 2 - 1 = t + 1 by omega,
    show t + 2 + 1 + s - 1 = t + s + 2 by omega, show t + 2 + 1 + s - 2 = t + s + 1 by omega]
  ring

end GIT
end ChoresWMMS

open ChoresWMMS ChoresWMMS.GIT Finset in
theorem solution (k i : ℕ) (hk : 2 ≤ k) (hi : 2 ≤ i) (a : T4Agent k) (ha : T4.agentGroup a = i) :
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)), i < g.val + 2 →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q q' : Fin ((2 ^ k) ^ (g.val + 1))), i < g.val + 2 →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) +
          (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q'⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))), g.val + 2 = i →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) = (thm4Instance k).w a) ∧
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)), g.val + 2 = i →
        T4.tSize k i ≤ p.val → (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = 0) ∧
    (∀ e : T4Item k, T4.inB i e = true → (thm4Instance k).v a e = 2 * (thm4Instance k).w a) ∧
    (∀ j : ℕ, 1 ≤ j → j < i → ∃ d : ℕ, T4.weight k j = 2 ^ d * (2 * (thm4Instance k).w a)) := by
  have hv : ∀ x, (thm4Instance k).v a x = T4.cost k i x := by
    intro x; simp [thm4Instance, ha]
  have hw : (thm4Instance k).w a = T4.weight k i := by simp [thm4Instance, ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g p h
    rw [hv]; simp [T4.cost, show ¬ g.val + 2 < i by omega, show g.val + 2 ≠ i by omega]
  · intro g q q' h
    rw [hv, hv]; simp [T4.cost, show ¬ g.val + 2 < i by omega, show g.val + 2 ≠ i by omega]
  · intro g q h
    rw [hv, hw]; simp [T4.cost, show ¬ g.val + 2 < i by omega, h]
  · intro g p h hp
    rw [hv]; simp [T4.cost, show ¬ g.val + 2 < i by omega, h, show ¬ p.val < T4.tSize k i by omega]
  · intro e he
    rw [hv, hw]
    rcases e with u | ⟨g, p | q⟩
    · simp [T4.cost, show i ≠ 1 by omega]
    · simp only [T4.inB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with h | ⟨h1, h2⟩
      · simp [T4.cost, h]
      · simp [T4.cost, h1, h2]
    · simp only [T4.inB, decide_eq_true_eq] at he
      simp [T4.cost, he]
  · intro j hj hji
    rw [hw]
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      exact ⟨_, divides_one k i hk hi⟩
    · exact ⟨_, divides_ge k i j hk h hji⟩
