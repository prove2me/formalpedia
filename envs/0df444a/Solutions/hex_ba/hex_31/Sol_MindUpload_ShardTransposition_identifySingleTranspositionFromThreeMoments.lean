-- Prove2me | solution 1 for MindUpload.ShardTransposition.identifySingleTranspositionFromThreeMoments
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T02:38:29.134546+00:00
-- url     : https://prove2.me/submissions/1a5f1af8-932c-4959-a66e-a04f012c102e

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem solution :
    (∀ (i j k l a b : ℤ), i < j → k < l → a ≠ 0 → b ≠ 0 →
      a*(j-i) = b*(l-k) →
      a*(j^2-i^2) = b*(l^2-k^2) →
      a*(j^3-i^3) = b*(l^3-k^3) →
      i = k ∧ j = l ∧ a = b) ∧
    (∃ i j k l a b : ℤ,
      i < j ∧ k < l ∧ a ≠ 0 ∧ b ≠ 0 ∧ i ≠ k ∧
      a*(j-i) = b*(l-k) ∧ a*(j^2-i^2) = b*(l^2-k^2)) := by
  constructor
  · intro i j k l a b hij hkl ha hb h1 h2 h3
    have hd₁pos : 0 < j - i := by omega
    have hd₂pos : 0 < l - k := by omega
    have hd₂ne : l - k ≠ 0 := ne_of_gt hd₂pos
    have hne : b * (l - k) ≠ 0 := mul_ne_zero hb hd₂ne
    -- Factor the second moment and cancel the common nonzero first moment.
    have e2 : (a * (j - i)) * (j + i) = (b * (l - k)) * (l + k) := by
      calc (a * (j - i)) * (j + i) = a * (j ^ 2 - i ^ 2) := by ring
        _ = b * (l ^ 2 - k ^ 2) := h2
        _ = (b * (l - k)) * (l + k) := by ring
    rw [h1] at e2
    have hs : j + i = l + k := mul_left_cancel₀ hne e2
    -- Factor the third moment the same way.
    have e3 : (a * (j - i)) * (j ^ 2 + j * i + i ^ 2)
        = (b * (l - k)) * (l ^ 2 + l * k + k ^ 2) := by
      calc (a * (j - i)) * (j ^ 2 + j * i + i ^ 2) = a * (j ^ 3 - i ^ 3) := by ring
        _ = b * (l ^ 3 - k ^ 3) := h3
        _ = (b * (l - k)) * (l ^ 2 + l * k + k ^ 2) := by ring
    rw [h1] at e3
    have hq : j ^ 2 + j * i + i ^ 2 = l ^ 2 + l * k + k ^ 2 :=
      mul_left_cancel₀ hne e3
    -- The identity 4q = 3s² + d² on both sides gives d₁² = d₂².
    have hid1 : 4 * (j ^ 2 + j * i + i ^ 2) = 3 * (j + i) ^ 2 + (j - i) ^ 2 := by ring
    have hid2 : 4 * (l ^ 2 + l * k + k ^ 2) = 3 * (l + k) ^ 2 + (l - k) ^ 2 := by ring
    have hs2 : (j + i) ^ 2 = (l + k) ^ 2 := by rw [hs]
    have hdsq : (j - i) ^ 2 = (l - k) ^ 2 := by linarith
    -- Equal squares of positive integers give equal differences.
    have hd_eq : j - i = l - k := by
      have hfactor : ((j - i) - (l - k)) * ((j - i) + (l - k)) = 0 := by
        have hexp : ((j - i) - (l - k)) * ((j - i) + (l - k))
            = (j - i) ^ 2 - (l - k) ^ 2 := by ring
        rw [hexp, hdsq, sub_self]
      rcases mul_eq_zero.mp hfactor with hdiff | hsum
      · omega
      · omega
    have ha_eq : a = b := by
      rw [hd_eq] at h1
      exact mul_right_cancel₀ hd₂ne h1
    exact ⟨by omega, by omega, ha_eq⟩
  · refine ⟨0, 3, 1, 2, 1, 3, by omega, by omega, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
