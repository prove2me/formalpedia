-- Prove2me | solution 1 for MindUpload.Paired.sharpPairedContrastAfterAttrition
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:47:25.4935+00:00
-- url     : https://prove2.me/submissions/78eaa6d9-a6ee-4bcb-b749-395e096518a6

import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Basic

def FeasibleAttrition (n p q k both a b c : ℤ) : Prop :=
  0 ≤ both ∧ both ≤ p ∧ both ≤ q ∧ p + q - both ≤ n ∧
  0 ≤ a ∧ a ≤ p - both ∧ 0 ≤ b ∧ b ≤ q - both ∧
  0 ≤ c ∧ c ≤ n - p - q + 2 * both ∧ a + b + c = k

theorem solution
    (n p q k : ℤ) (hp : 0 ≤ p) (hpn : p ≤ n) (hq : 0 ≤ q) (hqn : q ≤ n)
    (hk : 0 ≤ k) (hkn : k ≤ n) :
    let L := max (p - q - k) (max (p - q - min p (n - q)) (k - n))
    (∀ both a b c : ℤ, FeasibleAttrition n p q k both a b c →
      L ≤ p - q - a + b) ∧
    (∃ both a b c : ℤ, FeasibleAttrition n p q k both a b c ∧
      p - q - a + b = L) := by
  refine ⟨?_, ?_⟩
  · intro both a b c h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    omega
  · have hminp : min p (n - q) ≤ p := min_le_left _ _
    have hminq : min p (n - q) ≤ n - q := min_le_right _ _
    rcases le_total (p - q - k) (max (p - q - min p (n - q)) (k - n)) with h | h
    · rcases le_total (p - q - min p (n - q)) (k - n) with h2 | h2
      · -- Case `k - n` is the maximum: take `a`, `c` at their caps.
        have hkp : p ≤ k := by omega
        have hknq : n - q ≤ k := by omega
        have h3 : p - q - k ≤ k - n := by
          have hh := h
          rwa [max_eq_right h2] at hh
        rw [max_eq_right h2, max_eq_right h3]
        refine ⟨max 0 (p + q - n), p - max 0 (p + q - n),
          q + k - n - max 0 (p + q - n), n - p - q + 2 * max 0 (p + q - n), ?_, by omega⟩
        unfold FeasibleAttrition
        omega
      · -- Case `p - q - min p (n - q)` is the maximum.
        have hle : p - q - k ≤ p - q - min p (n - q) := by
          have hh := h
          rwa [max_eq_left h2] at hh
        rw [max_eq_left h2, max_eq_right hle]
        by_cases hm : p ≤ n - q
        · rw [min_eq_left hm] at hle h2 ⊢
          have hkp : p ≤ k := by omega
          have hk1 : k ≤ n - q := by omega
          refine ⟨0, p, 0, k - p, ?_, by omega⟩
          unfold FeasibleAttrition
          omega
        · have hm' : n - q ≤ p := le_of_not_ge hm
          rw [min_eq_right hm'] at hle h2 ⊢
          have hkp : k ≤ p := by omega
          have hk1 : n - q ≤ k := by omega
          refine ⟨p + q - n, n - q, 0, k - (n - q), ?_, by omega⟩
          unfold FeasibleAttrition
          omega
    · -- Case `p - q - k` is the maximum: take `b = c = 0`, `a = k`.
      have hT2 : p - q - min p (n - q) ≤ p - q - k := le_trans (le_max_left _ _) h
      have hkp : k ≤ p := by omega
      have hknq : k ≤ n - q := by omega
      rw [max_eq_left h]
      refine ⟨max 0 (p + q - n), k, 0, 0, ?_, by omega⟩
      unfold FeasibleAttrition
      omega
